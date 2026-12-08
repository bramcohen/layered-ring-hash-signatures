import Mathlib

/-!
# Layered-ring few-time signature: the model

A precise statement of what the coverage bound is about, in the forward-computation model:

* the ring (`offset`, `node`, `sibling`);
* signatures and what each one discloses (`Sig`, `Sig.reveals`);
* what can be computed forwards from a set of disclosed values (`Known`);
* when a target is covered (`Covered`), with the top-tree condition relaxed to its lowest
  level, which only makes covering easier;
* `coverCount`, the number of (target, history) pairs in which the target is covered.  The
  coverage probability `C(q)` of the paper is `coverCount` divided by the number of pairs.

Proved here: `card_at_node`, the fact that a uniformly random signature is at any given node
of any given layer with probability exactly `1 / m`; `leave_distance` and
`two_mul_offset_succ`, which place a signature that has just left the route two offsets away
from it, the starting point of Lemma N.  The coverage bound itself is not proved
in Lean; `ring_bound.py` computes it and `BOUND.md` lists the remaining steps.
-/

namespace RingCert

open Finset

variable (m : ℕ) [NeZero m] (D : ℕ)

/-- The offset of layer `i`: `2⁻ⁱ` in `ZMod m` (`m` odd). -/
def offset (i : ℕ) : ZMod m := ((2 : ZMod m)⁻¹) ^ i

/-- How far a route has moved from its start node after `i` layers. -/
def shift (b : Fin D → Bool) : ℕ → ZMod m
  | 0 => 0
  | i + 1 => shift b i + (if h : i < D then (if b ⟨i, h⟩ then offset m i else 0) else 0)

/-- The node of layer `i` on the route that starts at `j₀` and takes the branch bits `b`. -/
def node (j₀ : ZMod m) (b : Fin D → Bool) (i : ℕ) : ZMod m := j₀ + shift m D b i

/-- The child of the route's node at layer `i` that the route does not take. -/
def sibling (j₀ : ZMod m) (b : Fin D → Bool) (i : Fin D) : ZMod m :=
  node m D j₀ b i + (if b i then 0 else offset m i)

/-- **Uniform position.**  Among all `m * 2 ^ D` routes, exactly `2 ^ D` are at a given node
`v` at a given layer `i`: a uniformly random route is there with probability `1 / m`. -/
theorem card_at_node (i : ℕ) (v : ZMod m) :
    (univ.filter fun p : ZMod m × (Fin D → Bool) => node m D p.1 p.2 i = v).card = 2 ^ D := by
  have h : (univ.filter fun p : ZMod m × (Fin D → Bool) => node m D p.1 p.2 i = v)
      = (univ : Finset (Fin D → Bool)).image (fun b => (v - shift m D b i, b)) := by
    ext ⟨j, b⟩
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, hj⟩
      refine ⟨b, mem_univ _, ?_⟩
      have : v - shift m D b i = j := by
        unfold node at hj
        rw [← hj]; ring
      rw [this]
    · rintro ⟨b', -, h12⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h12
      subst h2
      refine ⟨mem_univ _, ?_⟩
      unfold node
      rw [← h1]; ring
  rw [h, card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)]
  simp

omit [NeZero m] in
/-- One step of a route. -/
theorem node_succ (j₀ : ZMod m) (b : Fin D → Bool) (i : ℕ) (h : i < D) :
    node m D j₀ b (i + 1) = node m D j₀ b i + (if b ⟨i, h⟩ then offset m i else 0) := by
  simp [node, shift, h, add_assoc]

omit [NeZero m] in
/-- Offsets halve: `2 * offset (i + 1) = offset i` when `2` is invertible (`m` odd). -/
theorem two_mul_offset_succ (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (i : ℕ) :
    2 * offset m (i + 1) = offset m i := by
  unfold offset
  rw [pow_succ]
  calc 2 * ((2 : ZMod m)⁻¹ ^ i * (2 : ZMod m)⁻¹)
      = (2 : ZMod m)⁻¹ ^ i * (2 * (2 : ZMod m)⁻¹) := by ring
    _ = (2 : ZMod m)⁻¹ ^ i := by rw [h2, mul_one]

omit [NeZero m] in
/-- **Leaving the route.**  If two routes are at the same node at layer `i` and take different
branches there, then at layer `i + 1` they are exactly one offset of layer `i` apart, which is
two offsets of layer `i + 1`.  This is the starting position `κ = 1` of Lemma N. -/
theorem leave_distance (j₀ j₁ : ZMod m) (b b' : Fin D → Bool) (i : ℕ) (h : i < D)
    (hsame : node m D j₀ b i = node m D j₁ b' i) (hdiff : b ⟨i, h⟩ ≠ b' ⟨i, h⟩) :
    node m D j₀ b (i + 1) - node m D j₁ b' (i + 1) = offset m i ∨
    node m D j₀ b (i + 1) - node m D j₁ b' (i + 1) = -offset m i := by
  rw [node_succ m D j₀ b i h, node_succ m D j₁ b' i h, hsame]
  cases hb : b ⟨i, h⟩ <;> cases hb' : b' ⟨i, h⟩ <;> simp_all

/-! ## Signatures, disclosed values, forward computation -/

/-- A signature: a route and one depth per layer plus one for the bottom secret.
(The fixed-sum rule on the depths is the predicate `ValidDepths`.) -/
structure Sig where
  start : ZMod m
  bits : Fin D → Bool
  depth : Fin (D + 1) → ℕ

/-- Depths are at most `c`, and every block of `g` consecutive depths sums to `E`. -/
def ValidDepths (c g E : ℕ) (d : Fin (D + 1) → ℕ) : Prop :=
  (∀ i, d i ≤ c) ∧
  ∀ k, (k + 1) * g ≤ D + 1 →
    (∑ i : Fin (D + 1), if k * g ≤ i.val ∧ i.val < (k + 1) * g then d i else 0) = E

/-- The values of the structure.  `sec j t` is the point `t` steps along the secret chain of
bottom node `j`.  `chain i j t` is the point `t` steps along the chain of node `j` of layer
`i`; `chain i j 0` is the node's own value. -/
inductive Val
  | sec (j : ZMod m) (t : ℕ)
  | chain (i : ℕ) (j : ZMod m) (t : ℕ)

/-- What one signature discloses: its bottom secret chain at depth `depth D`, and for every
layer the sibling's chain at that layer's depth.  (Depth `e` means position `c - e`.) -/
def Sig.reveals (c : ℕ) (σ : Sig m D) : Set (Val m) :=
  {x | x = Val.sec (node m D σ.start σ.bits D) (c - σ.depth (Fin.last D)) ∨
       ∃ i : Fin D, x = Val.chain (i.val + 1) (sibling m D σ.start σ.bits i)
         (c - σ.depth i.castSucc)}

/-- Values computable forwards from what the signatures in `H` disclosed. -/
inductive Known (c : ℕ) (H : Set (Sig m D)) : Val m → Prop
  | revealed (σ : Sig m D) (x : Val m) : σ ∈ H → x ∈ σ.reveals m D c → Known c H x
  | sec_step (j : ZMod m) (t : ℕ) : t < c → Known c H (Val.sec j t) → Known c H (Val.sec j (t + 1))
  | bottom (j : ZMod m) : Known c H (Val.sec j c) → Known c H (Val.chain D j 0)
  | chain_step (i : ℕ) (j : ZMod m) (t : ℕ) :
      t < c → Known c H (Val.chain i j t) → Known c H (Val.chain i j (t + 1))
  | hash (i : ℕ) (j : ZMod m) : i < D →
      Known c H (Val.chain (i + 1) j c) → Known c H (Val.chain (i + 1) (j + offset m i) c) →
      Known c H (Val.chain i j 0)

/-- A target (a route and depths) is covered by the history `H`: every value its signature
must open is computable.  The top-tree condition is relaxed to its lowest level: some
signature of `H` starts at the target's start node, or the neighbouring leaf of the top tree
is padding, or its value is computable. -/
def Covered (c : ℕ) (H : Set (Sig m D)) (τ : Sig m D) : Prop :=
  Known m D c H (Val.sec (node m D τ.start τ.bits D) (c - τ.depth (Fin.last D))) ∧
  (∀ i : Fin D, Known m D c H
    (Val.chain (i.val + 1) (sibling m D τ.start τ.bits i) (c - τ.depth i.castSucc))) ∧
  ((∃ σ ∈ H, σ.start = τ.start) ∨ m ≤ Nat.xor τ.start.val 1 ∨
    Known m D c H (Val.chain 0 ((Nat.xor τ.start.val 1 : ℕ) : ZMod m) 0))

omit [NeZero m] in
/-- Covering is monotone in the history: more signatures never hurt the forger. -/
theorem Known.mono {c : ℕ} {H H' : Set (Sig m D)} (hH : H ⊆ H') {x : Val m}
    (hx : Known m D c H x) : Known m D c H' x := by
  induction hx with
  | revealed σ x hσ hr => exact Known.revealed σ x (hH hσ) hr
  | sec_step j t ht _ ih => exact Known.sec_step j t ht ih
  | bottom j _ ih => exact Known.bottom j ih
  | chain_step i j t ht _ ih => exact Known.chain_step i j t ht ih
  | hash i j hi _ _ ih1 ih2 => exact Known.hash i j hi ih1 ih2

omit [NeZero m] in
theorem Covered.mono {c : ℕ} {H H' : Set (Sig m D)} (hH : H ⊆ H') {τ : Sig m D}
    (h : Covered m D c H τ) : Covered m D c H' τ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.mono m D hH, fun i => (h2 i).mono m D hH, ?_⟩
  rcases h3 with ⟨σ, hσ, hs⟩ | h | h
  · exact Or.inl ⟨σ, hH hσ, hs⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.mono m D hH))

end RingCert
