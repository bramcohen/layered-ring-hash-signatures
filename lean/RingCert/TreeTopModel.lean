import RingCert.TreeTop

/-!
# The tree-top ring: the forward-computation model

`T` steps from the root (node `0` of layer `0`) to the bottom layer; every node of layers
`1 … T` has a chain of `c` steps starting from its own value, the bottom nodes also a secret
chain.  A signature is a route (branch bits) and a depth per coordinate: coordinate `i < T` is
the sibling at layer `i + 1`, coordinate `T` the bottom secret.  Depth `e` discloses position
`c - e` of the chain, from which everything later on the chain can be computed.  (Plain layers
are the case where every signature has depth `c` there.)

* `Known H x` : `x` can be computed forwards from what the signatures in `H` disclosed.
* `Covered H τ` : everything the signature `τ` would have to disclose is `Known`.

Proved here:

* `Known.mono`, `Covered.mono` : more signatures never hurt the forger.
* `Known.chain_le`, `Known.sec_le` : chains run forwards.
* `path_node_known` : **every signature makes the value of each node on its own route
  computable.**  In particular a signature that leaves the target's route passes through the
  target's sibling and so makes that sibling's whole chain known.
* `chain_normal` : a chain point is known exactly when the node's value is computable or some
  signature disclosed a point at or before it.  This is the normal form the coverage bound
  reasons about: "a signature taking the same step revealed it deep enough, or the sibling is
  computable".
* `covered_self` : a signature covers itself.
-/

namespace RingCert.TreeTop

variable (m T c : ℕ)

/-- A signature: branch bits and a depth per coordinate. -/
structure Sig where
  bits : ℕ → Bool
  depth : ℕ → ℕ

/-- The values of the structure: `sec j t` is `t` steps along the secret chain of bottom node
`j`; `chain i j t` is `t` steps along the chain of node `j` of layer `i`, `chain i j 0` being
the node's own value. -/
inductive Val
  | sec (j : ZMod m) (t : ℕ)
  | chain (i : ℕ) (j : ZMod m) (t : ℕ)

/-- What one signature discloses. -/
def Sig.reveals (σ : Sig) : Set (Val m) :=
  {x | x = Val.sec (shift m σ.bits T) (c - σ.depth T) ∨
       ∃ i, i < T ∧ x = Val.chain (i + 1) (sibling m σ.bits i) (c - σ.depth i)}

/-- Values computable forwards from what the signatures in `H` disclosed.  The children of node
`j` of layer `i` are the nodes `j` and `j + offset i` of layer `i + 1`. -/
inductive Known (H : Set Sig) : Val m → Prop
  | revealed (σ : Sig) (x : Val m) : σ ∈ H → x ∈ σ.reveals m T c → Known H x
  | sec_step (j : ZMod m) (t : ℕ) : Known H (Val.sec j t) → Known H (Val.sec j (t + 1))
  | bottom (j : ZMod m) : Known H (Val.sec j c) → Known H (Val.chain T j 0)
  | chain_step (i : ℕ) (j : ZMod m) (t : ℕ) :
      Known H (Val.chain i j t) → Known H (Val.chain i j (t + 1))
  | hash (i : ℕ) (j : ZMod m) : i < T →
      Known H (Val.chain (i + 1) j c) → Known H (Val.chain (i + 1) (j + offset m i) c) →
      Known H (Val.chain i j 0)

/-- The target `τ` is covered by `H`: every value its signature discloses is computable. -/
def Covered (H : Set Sig) (τ : Sig) : Prop :=
  Known m T c H (Val.sec (shift m τ.bits T) (c - τ.depth T)) ∧
  ∀ i, i < T → Known m T c H (Val.chain (i + 1) (sibling m τ.bits i) (c - τ.depth i))

variable {m T c}

theorem Known.mono {H H' : Set Sig} (hH : H ⊆ H') {x : Val m} (hx : Known m T c H x) :
    Known m T c H' x := by
  induction hx with
  | revealed σ x hσ hr => exact Known.revealed σ x (hH hσ) hr
  | sec_step j t _ ih => exact Known.sec_step j t ih
  | bottom j _ ih => exact Known.bottom j ih
  | chain_step i j t _ ih => exact Known.chain_step i j t ih
  | hash i j hi _ _ ih1 ih2 => exact Known.hash i j hi ih1 ih2

theorem Covered.mono {H H' : Set Sig} (hH : H ⊆ H') {τ : Sig} (h : Covered m T c H τ) :
    Covered m T c H' τ :=
  ⟨h.1.mono hH, fun i hi => (h.2 i hi).mono hH⟩

/-- Chains run forwards. -/
theorem Known.chain_le {H : Set Sig} {i : ℕ} {j : ZMod m} {t t' : ℕ}
    (h : Known m T c H (Val.chain i j t)) (ht : t ≤ t') : Known m T c H (Val.chain i j t') := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Known.chain_step i j n ih

theorem Known.sec_le {H : Set Sig} {j : ZMod m} {t t' : ℕ}
    (h : Known m T c H (Val.sec j t)) (ht : t ≤ t') : Known m T c H (Val.sec j t') := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Known.sec_step j n ih

/-- One step of a route. -/
theorem shift_succ (b : ℕ → Bool) (i : ℕ) :
    shift m b (i + 1) = shift m b i + (if b i then offset m i else 0) := rfl

/-- **A signature makes its own route computable.**  The value of the node of every layer on
the route of a signature in `H` is known. -/
theorem path_node_known {H : Set Sig} {σ : Sig} (hσ : σ ∈ H) :
    ∀ n, n ≤ T → Known m T c H (Val.chain (T - n) (shift m σ.bits (T - n)) 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hs : Known m T c H (Val.sec (shift m σ.bits T) (c - σ.depth T)) :=
      Known.revealed σ _ hσ (Or.inl rfl)
    exact Known.bottom _ (hs.sec_le (Nat.sub_le _ _))
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    set i := T - (k + 1) with hi
    have hsucc : T - k = i + 1 := by omega
    rw [hsucc] at ih'
    have hiT : i < T := by omega
    -- the sibling's chain end, from the signature's own disclosure
    have hsib : Known m T c H (Val.chain (i + 1) (sibling m σ.bits i) c) :=
      (Known.revealed σ _ hσ (Or.inr ⟨i, hiT, rfl⟩)).chain_le (Nat.sub_le _ _)
    -- the route's own next node, from below
    have hown : Known m T c H (Val.chain (i + 1) (shift m σ.bits (i + 1)) c) :=
      ih'.chain_le (Nat.zero_le _)
    rw [sibling_eq] at hsib
    rw [shift_succ] at hown
    cases hb : σ.bits i
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hsib hown
      exact Known.hash i _ hiT hown hsib
    · simp only [hb, ↓reduceIte, add_zero] at hsib hown
      exact Known.hash i _ hiT hsib hown

/-- The same, indexed by the layer. -/
theorem path_node_known' {H : Set Sig} {σ : Sig} (hσ : σ ∈ H) (i : ℕ) (hi : i ≤ T) :
    Known m T c H (Val.chain i (shift m σ.bits i) 0) := by
  have := path_node_known (m := m) (T := T) (c := c) hσ (T - i) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self hi] at this

/-- **Normal form of a known chain point.**  If a point of a node's chain is known, then the
node's own value is computable, or some signature disclosed a point of that chain at or before
it. -/
theorem chain_normal {H : Set Sig} {i : ℕ} {j : ZMod m} {t : ℕ}
    (h : Known m T c H (Val.chain i j t)) :
    Known m T c H (Val.chain i j 0) ∨
      ∃ σ ∈ H, ∃ t', t' ≤ t ∧ Val.chain i j t' ∈ σ.reveals m T c := by
  have key : ∀ x : Val m, Known m T c H x →
      match x with
      | Val.chain i j t => Known m T c H (Val.chain i j 0) ∨
          ∃ σ ∈ H, ∃ t', t' ≤ t ∧ Val.chain i j t' ∈ σ.reveals m T c
      | Val.sec _ _ => True := by
    intro x hx
    induction hx with
    | revealed σ x hσ hr =>
      cases x with
      | sec j t => trivial
      | chain i j t => exact Or.inr ⟨σ, hσ, t, le_rfl, hr⟩
    | sec_step j t _ _ => trivial
    | bottom j hj _ => exact Or.inl (Known.bottom j hj)
    | chain_step i j t _ ih =>
      rcases ih with h0 | ⟨σ, hσ, t', ht', hr⟩
      · exact Or.inl h0
      · exact Or.inr ⟨σ, hσ, t', Nat.le_succ_of_le ht', hr⟩
    | hash i j hi h1 h2 _ _ => exact Or.inl (Known.hash i j hi h1 h2)
  exact key _ h

/-- The converse: either alternative makes the point known. -/
theorem chain_of_normal {H : Set Sig} {i : ℕ} {j : ZMod m} {t : ℕ}
    (h : Known m T c H (Val.chain i j 0) ∨
      ∃ σ ∈ H, ∃ t', t' ≤ t ∧ Val.chain i j t' ∈ σ.reveals m T c) :
    Known m T c H (Val.chain i j t) := by
  rcases h with h0 | ⟨σ, hσ, t', ht', hr⟩
  · exact h0.chain_le (Nat.zero_le _)
  · exact (Known.revealed σ _ hσ hr).chain_le ht'

/-- A signature covers itself. -/
theorem covered_self {H : Set Sig} {σ : Sig} (hσ : σ ∈ H) : Covered m T c H σ :=
  ⟨Known.revealed σ _ hσ (Or.inl rfl), fun i hi => Known.revealed σ _ hσ (Or.inr ⟨i, hi, rfl⟩)⟩

/-- **A signature that leaves the route frees the layer.**  If a signature in `H` stands on the
target's sibling at layer `i + 1`, every point of that sibling's chain is known, whatever depth
the target needs. -/
theorem sibling_free_of_on_sibling {H : Set Sig} {σ : Sig} (hσ : σ ∈ H) (τ : Sig) (i : ℕ)
    (hi : i < T) (h : shift m σ.bits (i + 1) = sibling m τ.bits i) (t : ℕ) :
    Known m T c H (Val.chain (i + 1) (sibling m τ.bits i) t) := by
  have := path_node_known' (m := m) (T := T) (c := c) hσ (i + 1) (by omega)
  rw [h] at this
  exact this.chain_le (Nat.zero_le _)

/-! ## Inversion: where a known value can come from -/

theorem mem_reveals_chain {σ : Sig} {L : ℕ} {j : ZMod m} {t : ℕ} :
    Val.chain L j t ∈ σ.reveals m T c ↔
      ∃ i, i < T ∧ L = i + 1 ∧ j = sibling m σ.bits i ∧ t = c - σ.depth i := by
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · cases h
    · injection h with h1 h2 h3
      exact ⟨i, hi, h1, h2, h3⟩
  · rintro ⟨i, hi, rfl, rfl, rfl⟩
    exact Or.inr ⟨i, hi, rfl⟩

theorem mem_reveals_sec {σ : Sig} {j : ZMod m} {t : ℕ} :
    Val.sec j t ∈ σ.reveals m T c ↔ j = shift m σ.bits T ∧ t = c - σ.depth T := by
  constructor
  · rintro (h | ⟨i, _, h⟩)
    · injection h with h1 h2
      exact ⟨h1, h2⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

/-- A known point of a bottom secret chain was disclosed, at or before it, by a signature that
ends on that bottom node. -/
theorem sec_normal {H : Set Sig} {j : ZMod m} {t : ℕ} (h : Known m T c H (Val.sec j t)) :
    ∃ σ ∈ H, j = shift m σ.bits T ∧ c - σ.depth T ≤ t := by
  have key : ∀ x : Val m, Known m T c H x →
      match x with
      | Val.sec j t => ∃ σ ∈ H, j = shift m σ.bits T ∧ c - σ.depth T ≤ t
      | Val.chain _ _ _ => True := by
    intro x hx
    induction hx with
    | revealed σ x hσ hr =>
      cases x with
      | sec j t =>
        obtain ⟨h1, h2⟩ := mem_reveals_sec.mp hr
        exact ⟨σ, hσ, h1, le_of_eq h2.symm⟩
      | chain i j t => trivial
    | sec_step j t _ ih =>
      obtain ⟨σ, hσ, h1, h2⟩ := ih
      exact ⟨σ, hσ, h1, Nat.le_succ_of_le h2⟩
    | bottom j _ _ => trivial
    | chain_step i j t _ _ => trivial
    | hash i j _ _ _ _ _ => trivial
  exact key _ h

/-- **Where a node's value can come from**: the bottom secret, its two children's chain ends,
or a signature that disclosed it outright (depth `c`). -/
theorem node_cases {H : Set Sig} {L : ℕ} {w : ZMod m} (h : Known m T c H (Val.chain L w 0)) :
    (L = T ∧ Known m T c H (Val.sec w c)) ∨
    (L < T ∧ Known m T c H (Val.chain (L + 1) w c) ∧
      Known m T c H (Val.chain (L + 1) (w + offset m L) c)) ∨
    (∃ σ ∈ H, Val.chain L w 0 ∈ σ.reveals m T c) := by
  generalize hx : Val.chain L w 0 = x at h
  cases h with
  | revealed σ x hσ hr => subst hx; exact Or.inr (Or.inr ⟨σ, hσ, hr⟩)
  | sec_step j t _ => cases hx
  | bottom j hj =>
    injection hx with h1 h2 _
    subst h1; subst h2
    exact Or.inl ⟨rfl, hj⟩
  | chain_step i j t _ => injection hx with _ _ h3; omega
  | hash i j hi h1 h2 =>
    injection hx with e1 e2 _
    subst e1; subst e2
    exact Or.inr (Or.inl ⟨hi, h1, h2⟩)

/-- **How a layer of the target can be covered.**  If the point the target needs on its sibling
chain at layer `i + 1` is known, then some signature has the same sibling at that layer and
discloses at least as deep, or the sibling's own value is computable. -/
theorem layer_cases {H : Set Sig} {τ : Sig} {i : ℕ}
    (h : Known m T c H (Val.chain (i + 1) (sibling m τ.bits i) (c - τ.depth i))) :
    (∃ σ ∈ H, sibling m σ.bits i = sibling m τ.bits i ∧ c - σ.depth i ≤ c - τ.depth i) ∨
    Known m T c H (Val.chain (i + 1) (sibling m τ.bits i) 0) := by
  rcases chain_normal h with h0 | ⟨σ, hσ, t', ht', hr⟩
  · exact Or.inr h0
  · obtain ⟨i', _, hL, hj, ht⟩ := mem_reveals_chain.mp hr
    have : i' = i := by omega
    subst this
    exact Or.inl ⟨σ, hσ, hj.symm, by omega⟩

end RingCert.TreeTop
