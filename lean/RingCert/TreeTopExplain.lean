import RingCert.TreeTopModel

/-!
# The tree-top ring: coverage in terms of positions and depths

`Known` is a closure under forward computation.  Here it is replaced by a definition by
recursion on the layer that mentions only where the signatures stand and how deep they
disclose:

* `Comp H d w` : the value of node `w` of layer `T - d` is computable.  At the bottom
  (`d = 0`): some signature ends on `w`, or one disclosed the value outright.  Above the
  bottom: one disclosed it outright, or both children are touched.
* `Touched H d u` : the chain end of node `u` of layer `T - d` is computable: the node is
  computable, or some signature disclosed a point of its chain.

`comp_iff` : `Known (chain (T - d) w 0) ↔ Comp H d w`.

`covered_iff` : a target is covered exactly when a signature ends on its bottom node and is at
least as deep there, and at every layer either a signature has the same sibling and is at least
as deep, or the sibling is computable.

`pre_flip`, `same_sibling_iff`, `on_sibling_iff` turn "has the same sibling" and "stands on the
sibling" into congruences between bit prefixes.
-/

namespace RingCert.TreeTop

variable {m T c : ℕ}

/-- Some signature in `H` disclosed a point of the chain of node `u` of layer `L`. -/
def Disclosed (m T c : ℕ) (H : Set Sig) (L : ℕ) (u : ZMod m) : Prop :=
  ∃ σ ∈ H, ∃ t, Val.chain L u t ∈ σ.reveals m T c

/-- `Comp m T c H d w`: the value of node `w` of layer `T - d` is computable from `H`. -/
def Comp (m T c : ℕ) (H : Set Sig) : ℕ → ZMod m → Prop
  | 0, w => (∃ σ ∈ H, w = shift m σ.bits T) ∨ ∃ σ ∈ H, Val.chain T w 0 ∈ σ.reveals m T c
  | d + 1, w =>
      (∃ σ ∈ H, Val.chain (T - (d + 1)) w 0 ∈ σ.reveals m T c) ∨
      ((Comp m T c H d w ∨ Disclosed m T c H (T - d) w) ∧
       (Comp m T c H d (w + offset m (T - (d + 1))) ∨
        Disclosed m T c H (T - d) (w + offset m (T - (d + 1)))))

/-- The chain end of node `u` of layer `T - d` is computable. -/
def Touched (m T c : ℕ) (H : Set Sig) (d : ℕ) (u : ZMod m) : Prop :=
  Comp m T c H d u ∨ Disclosed m T c H (T - d) u

/-- Disclosed points lie on the chain: their position is at most `c`. -/
theorem reveals_pos_le {σ : Sig} {L : ℕ} {u : ZMod m} {t : ℕ}
    (h : Val.chain L u t ∈ σ.reveals m T c) : t ≤ c := by
  obtain ⟨i, _, _, _, ht⟩ := mem_reveals_chain.mp h
  omega

/-- A chain end is known exactly when the node is computable or a point of the chain was
disclosed. -/
theorem end_known_iff {H : Set Sig} {L : ℕ} {u : ZMod m} :
    Known m T c H (Val.chain L u c) ↔
      Known m T c H (Val.chain L u 0) ∨ Disclosed m T c H L u := by
  constructor
  · intro h
    rcases chain_normal h with h0 | ⟨σ, hσ, t', _, hr⟩
    · exact Or.inl h0
    · exact Or.inr ⟨σ, hσ, t', hr⟩
  · rintro (h0 | ⟨σ, hσ, t, hr⟩)
    · exact h0.chain_le (Nat.zero_le _)
    · exact (Known.revealed σ _ hσ hr).chain_le (reveals_pos_le hr)

/-- **Computable nodes.**  The value of a node is known exactly when it is computable in the
sense of `Comp`. -/
theorem comp_iff {H : Set Sig} :
    ∀ d, d ≤ T → ∀ w : ZMod m, Known m T c H (Val.chain (T - d) w 0) ↔ Comp m T c H d w := by
  intro d
  induction d with
  | zero =>
    intro _ w
    simp only [Nat.sub_zero, Comp]
    constructor
    · intro h
      rcases node_cases h with ⟨_, hs⟩ | ⟨hlt, _⟩ | h3
      · obtain ⟨σ, hσ, hj, _⟩ := sec_normal hs
        exact Or.inl ⟨σ, hσ, hj⟩
      · omega
      · exact Or.inr h3
    · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, hr⟩)
      · have hs : Known m T c H (Val.sec (shift m σ.bits T) (c - σ.depth T)) :=
          Known.revealed σ _ hσ (Or.inl rfl)
        exact Known.bottom _ (hs.sec_le (Nat.sub_le _ _))
      · exact Known.revealed σ _ hσ hr
  | succ d ih =>
    intro hd w
    have ih' := ih (by omega)
    have hL : T - (d + 1) < T := by omega
    have hsucc : T - (d + 1) + 1 = T - d := by omega
    simp only [Comp]
    constructor
    · intro h
      rcases node_cases h with ⟨hT, _⟩ | ⟨_, h1, h2⟩ | h3
      · omega
      · rw [hsucc] at h1 h2
        refine Or.inr ⟨?_, ?_⟩
        · rcases end_known_iff.mp h1 with h0 | hdis
          · exact Or.inl ((ih' _).mp h0)
          · exact Or.inr hdis
        · rcases end_known_iff.mp h2 with h0 | hdis
          · exact Or.inl ((ih' _).mp h0)
          · exact Or.inr hdis
      · exact Or.inl h3
    · rintro (⟨σ, hσ, hr⟩ | ⟨h1, h2⟩)
      · exact Known.revealed σ _ hσ hr
      · have k1 : Known m T c H (Val.chain (T - d) w c) :=
          end_known_iff.mpr (h1.imp (ih' _).mpr id)
        have k2 : Known m T c H (Val.chain (T - d) (w + offset m (T - (d + 1))) c) :=
          end_known_iff.mpr (h2.imp (ih' _).mpr id)
        rw [← hsucc] at k1 k2
        exact Known.hash _ _ hL k1 k2

/-- `comp_iff` indexed by the layer. -/
theorem comp_iff' {H : Set Sig} (L : ℕ) (hL : L ≤ T) (w : ZMod m) :
    Known m T c H (Val.chain L w 0) ↔ Comp m T c H (T - L) w := by
  have := comp_iff (m := m) (T := T) (c := c) (H := H) (T - L) (Nat.sub_le _ _) w
  rwa [Nat.sub_sub_self hL] at this

/-- **Coverage in terms of positions and depths.**  A target is covered exactly when

* a signature ends on its bottom node and discloses the bottom secret at least as deep, and
* at every layer, a signature has the same sibling and discloses it at least as deep, or the
  sibling's value is computable. -/
theorem covered_iff {H : Set Sig} {τ : Sig} :
    Covered m T c H τ ↔
      (∃ σ ∈ H, shift m τ.bits T = shift m σ.bits T ∧ c - σ.depth T ≤ c - τ.depth T) ∧
      ∀ i, i < T →
        (∃ σ ∈ H, sibling m σ.bits i = sibling m τ.bits i ∧ c - σ.depth i ≤ c - τ.depth i) ∨
        Comp m T c H (T - (i + 1)) (sibling m τ.bits i) := by
  constructor
  · rintro ⟨hs, hl⟩
    refine ⟨sec_normal hs, fun i hi => ?_⟩
    rcases layer_cases (hl i hi) with h | h
    · exact Or.inl h
    · exact Or.inr ((comp_iff' (i + 1) (by omega) _).mp h)
  · rintro ⟨⟨σ, hσ, hj, hd⟩, hl⟩
    refine ⟨?_, fun i hi => ?_⟩
    · have : Known m T c H (Val.sec (shift m σ.bits T) (c - σ.depth T)) :=
        Known.revealed σ _ hσ (Or.inl rfl)
      rw [hj]
      exact this.sec_le hd
    · rcases hl i hi with ⟨σ, hσ, hj, hd⟩ | h
      · have : Known m T c H (Val.chain (i + 1) (sibling m σ.bits i) (c - σ.depth i)) :=
          Known.revealed σ _ hσ (Or.inr ⟨i, hi, rfl⟩)
        rw [← hj]
        exact this.chain_le hd
      · exact ((comp_iff' (i + 1) (by omega) _).mpr h).chain_le (Nat.zero_le _)

/-! ## Sibling conditions as congruences between prefixes -/

/-- The prefix of the route that goes to the sibling. -/
theorem pre_flip (b : ℕ → Bool) (i : ℕ) :
    pre (flip b i) (i + 1) = 2 * pre b i + (if b i then 0 else 1) := by
  have h1 : pre (flip b i) i = pre b i := pre_congr _ _ i (fun l hl => flip_below b i l hl)
  simp only [pre, h1]
  unfold flip
  cases b i <;> simp

/-- Two routes have the same sibling at layer `i + 1` exactly when the prefixes of their
sibling routes agree modulo `m`. -/
theorem same_sibling_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    sibling m b i = sibling m t i ↔
      2 * pre b i + (if b i then 0 else 1) ≡ 2 * pre t i + (if t i then 0 else 1) [MOD m] := by
  unfold sibling
  rw [same_node_iff m h2, pre_flip, pre_flip]

/-- A route stands on the target's sibling at layer `i + 1` exactly when its prefix agrees
modulo `m` with the prefix of the target's sibling route. -/
theorem on_sibling_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    shift m b (i + 1) = sibling m t i ↔
      2 * pre b i + (if b i then 1 else 0) ≡ 2 * pre t i + (if t i then 0 else 1) [MOD m] := by
  unfold sibling
  rw [same_node_iff m h2, pre_flip]
  rfl

/-! ## Who can help at a layer: on the route, or beside it -/

/-- A route's position at layer `i` depends only on its bits below `i`. -/
theorem shift_congr (b b' : ℕ → Bool) (i : ℕ) (h : ∀ l < i, b l = b' l) :
    shift m b i = shift m b' i := by
  induction i with
  | zero => rfl
  | succ n ih =>
    simp only [shift]
    rw [ih (fun l hl => h l (Nat.lt_succ_of_lt hl)), h n (Nat.lt_succ_self n)]

/-- `b` stands, at layer `i`, on the other parent of the target's sibling: the node next to the
target's own, on the side of the child the target does not take. -/
def Beside (m : ℕ) (b t : ℕ → Bool) (i : ℕ) : Prop :=
  (t i = false ∧ shift m b i = shift m t i + offset m i) ∨
  (t i = true ∧ shift m b i + offset m i = shift m t i)

/-- **Who discloses a point of the target's sibling chain**: a signature on the target's node
taking the same step, or one beside it taking the other step (moving away from the sibling). -/
theorem same_sibling_cases (b t : ℕ → Bool) (i : ℕ) :
    sibling m b i = sibling m t i ↔
      (shift m b i = shift m t i ∧ b i = t i) ∨ (Beside m b t i ∧ b i ≠ t i) := by
  rw [sibling_eq, sibling_eq]
  unfold Beside
  cases hb : b i <;> cases ht : t i <;> simp [eq_comm]

/-- **Who makes the target's sibling computable by standing on it**: a signature on the
target's node taking the other step (it leaves the route), or one beside it taking the same
step (it moves onto the sibling). -/
theorem on_sibling_cases (b t : ℕ → Bool) (i : ℕ) :
    shift m b (i + 1) = sibling m t i ↔
      (shift m b i = shift m t i ∧ b i ≠ t i) ∨ (Beside m b t i ∧ b i = t i) := by
  rw [sibling_eq, shift_succ]
  unfold Beside
  cases hb : b i <;> cases ht : t i <;> simp [eq_comm]

/-- **Nobody is beside the route in the tree.**  While `2 ^ (i + 1) ≤ m` no route stands on
the other parent of the target's sibling at layer `i`: there the sibling has only one parent
that any route reaches.  So in the tree layers only signatures on the target's own node matter. -/
theorem not_beside_tree (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ)
    (hi : 2 ^ (i + 1) ≤ m) : ¬ Beside m b t i := by
  intro hbe
  -- give `b` the target's bit at layer `i`; its position at layer `i` is unchanged
  set b' : ℕ → Bool := fun l => if l = i then t i else b l with hb'
  have hsh : shift m b' i = shift m b i :=
    shift_congr b' b i (fun l hl => by simp only [hb', show l ≠ i by omega, ↓reduceIte])
  have hbit : b' i = t i := by simp [hb']
  have hbe' : Beside m b' t i := by
    unfold Beside at hbe ⊢
    rw [hsh]
    exact hbe
  have hon := (on_sibling_cases b' t i).mpr (Or.inr ⟨hbe', hbit⟩)
  exact (on_sibling_tree m h2 b' t i hi hon).2 hbit

/-- In the tree, the only signatures that disclose a point of the target's sibling chain are
those on the target's node taking the same step. -/
theorem same_sibling_tree_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool)
    (i : ℕ) (hi : 2 ^ (i + 1) ≤ m) :
    sibling m b i = sibling m t i ↔ shift m b i = shift m t i ∧ b i = t i := by
  rw [same_sibling_cases]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h (not_beside_tree h2 b t i hi)
  · exact Or.inl

/-- In the tree, the only signatures standing on the target's sibling are those that were on
the target's node and took the other step. -/
theorem on_sibling_tree_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool)
    (i : ℕ) (hi : 2 ^ (i + 1) ≤ m) :
    shift m b (i + 1) = sibling m t i ↔ shift m b i = shift m t i ∧ b i ≠ t i := by
  rw [on_sibling_cases]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h (not_beside_tree h2 b t i hi)
  · exact Or.inl

end RingCert.TreeTop
