import Mathlib

/-!
# The tree-top ring: positions

Every route starts at node `0`.  At layer `i` a route with branch bits `b` stands at
`shift b i = Σ_{l < i} b l * 2⁻ˡ` in `ZMod m` (`m` odd).  The facts here turn that into integer
arithmetic on `pre b i`, the first `i` bits read as a binary number:

* `shift_eq` : `2 ^ i * shift b i = 2 * pre b i`.  So two routes are at the same node of layer
  `i` exactly when their `i`-bit prefixes agree modulo `m` (`same_node_iff`).  This is the ring
  as the doubling map `n ↦ 2 n + bit (mod m)`.
* `tree_inj` : while `2 ^ i ≤ m`, the same node means the same first `i` bits.  The first
  `k = ⌊log₂ m⌋` layers are a binary tree; this is why the tree block of the coverage bound
  involves only signatures that share the target's prefix.
* `card_at_node_le` : among the `2 ^ i` prefixes at most `⌈2 ^ i / m⌉` are at any one node of
  layer `i`.  A signature about which nothing is known is at a given node with probability at
  most `⌈2 ^ i / m⌉ / 2 ^ i` (the weight of an unused signature in `treetop_light.py`).
-/

namespace RingCert.TreeTop

open Finset

/-- The first `i` branch bits as a binary number, most significant first. -/
def pre (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * pre b i + (if b i then 1 else 0)

theorem pre_lt (b : ℕ → Bool) (i : ℕ) : pre b i < 2 ^ i := by
  induction i with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre]
    have hx : (if b n then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    rw [pow_succ]
    omega

/-- `pre` determines the bits it reads. -/
theorem pre_inj (b b' : ℕ → Bool) (i : ℕ) (h : pre b i = pre b' i) : ∀ l < i, b l = b' l := by
  induction i with
  | zero => intro l hl; omega
  | succ n ih =>
    simp only [pre] at h
    have hx : (if b n then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    have hx' : (if b' n then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    have h1 : (if b n then 1 else 0 : ℕ) = (if b' n then 1 else 0) := by omega
    have h2 : pre b n = pre b' n := by omega
    have hb : b n = b' n := by
      cases hbn : b n <;> cases hbn' : b' n <;> simp [hbn, hbn'] at h1 ⊢
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h3 | h3
    · exact ih h2 l h3
    · rw [h3]; exact hb

/-- Bits that agree below `i` give the same prefix. -/
theorem pre_congr (b b' : ℕ → Bool) (i : ℕ) (h : ∀ l < i, b l = b' l) : pre b i = pre b' i := by
  induction i with
  | zero => rfl
  | succ n ih =>
    simp only [pre]
    rw [ih (fun l hl => h l (Nat.lt_succ_of_lt hl)), h n (Nat.lt_succ_self n)]

variable (m : ℕ)

/-- The offset of layer `i`: `2⁻ⁱ` in `ZMod m`. -/
def offset (i : ℕ) : ZMod m := ((2 : ZMod m)⁻¹) ^ i

/-- Where a route from node `0` with branch bits `b` stands at layer `i`. -/
def shift (b : ℕ → Bool) : ℕ → ZMod m
  | 0 => 0
  | i + 1 => shift b i + (if b i then offset m i else 0)

theorem two_pow_mul_offset (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (i : ℕ) :
    (2 : ZMod m) ^ i * offset m i = 1 := by
  unfold offset
  rw [← mul_pow, h2, one_pow]

/-- **The ring as a doubling map.**  `2 ^ i` times the position is twice the prefix. -/
theorem shift_eq (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b : ℕ → Bool) (i : ℕ) :
    (2 : ZMod m) ^ i * shift m b i = 2 * (pre b i : ZMod m) := by
  induction i with
  | zero => simp [shift, pre]
  | succ n ih =>
    have hoff := two_pow_mul_offset m h2 n
    simp only [shift, pre]
    cases hb : b n
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      push_cast
      linear_combination 2 * ih
    · simp only [↓reduceIte]
      push_cast
      linear_combination 2 * ih + 2 * hoff

/-- Two routes are at the same node of layer `i` exactly when their prefixes agree mod `m`. -/
theorem same_node_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b b' : ℕ → Bool) (i : ℕ) :
    shift m b i = shift m b' i ↔ pre b i ≡ pre b' i [MOD m] := by
  have e := shift_eq m h2 b i
  have e' := shift_eq m h2 b' i
  have hinv : ∀ x y : ZMod m, (2 : ZMod m) * x = 2 * y → x = y := by
    intro x y hxy
    have := congrArg (fun z => (2 : ZMod m)⁻¹ * z) hxy
    simp only [← mul_assoc] at this
    rwa [mul_comm ((2 : ZMod m)⁻¹) 2, h2, one_mul, one_mul] at this
  have hpow : ∀ x y : ZMod m, (2 : ZMod m) ^ i * x = 2 ^ i * y → x = y := by
    intro x y hxy
    have := congrArg (fun z => offset m i * z) hxy
    simp only [← mul_assoc] at this
    rwa [mul_comm (offset m i) (2 ^ i), two_pow_mul_offset m h2 i, one_mul, one_mul] at this
  rw [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    apply hinv
    rw [← e, ← e', h]
  · intro h
    apply hpow
    rw [e, e', h]

/-- **The top is a tree.**  While `2 ^ i ≤ m`, routes at the same node of layer `i` have the
same first `i` branch bits. -/
theorem tree_inj (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b b' : ℕ → Bool) (i : ℕ)
    (hi : 2 ^ i ≤ m) (h : shift m b i = shift m b' i) : ∀ l < i, b l = b' l := by
  have hmod := (same_node_iff m h2 b b' i).mp h
  have := Nat.ModEq.eq_of_lt_of_lt hmod (lt_of_lt_of_le (pre_lt b i) hi)
    (lt_of_lt_of_le (pre_lt b' i) hi)
  exact pre_inj b b' i this

/-- In the tree, being at the same node is the same as having the same prefix. -/
theorem tree_same_node_iff (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b b' : ℕ → Bool) (i : ℕ)
    (hi : 2 ^ i ≤ m) : shift m b i = shift m b' i ↔ ∀ l < i, b l = b' l := by
  constructor
  · exact tree_inj m h2 b b' i hi
  · intro h
    rw [same_node_iff m h2, pre_congr b b' i h]

/-- A route's bits with the bit at layer `i` flipped: the route that goes to the sibling. -/
def flip (b : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun l => if l = i then !b l else b l

/-- The child of the route's node at layer `i` that the route does not take. -/
def sibling (b : ℕ → Bool) (i : ℕ) : ZMod m := shift m (flip b i) (i + 1)

theorem flip_below (b : ℕ → Bool) (i l : ℕ) (h : l < i) : flip b i l = b l := by
  unfold flip
  simp only [show l ≠ i by omega, ↓reduceIte]

/-- The sibling hangs off the route's own node. -/
theorem sibling_eq (b : ℕ → Bool) (i : ℕ) :
    sibling m b i = shift m b i + (if b i then 0 else offset m i) := by
  have hpre : shift m (flip b i) i = shift m b i := by
    have : ∀ n, n ≤ i → shift m (flip b i) n = shift m b n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [shift]
        rw [ih (by omega), flip_below b i k (by omega)]
    exact this i le_rfl
  unfold sibling
  simp only [shift]
  rw [hpre]
  unfold flip
  cases b i <;> simp

/-- **Who discloses a sibling in the tree.**  If two routes have the same sibling at layer
`i + 1` and `2 ^ (i + 1) ≤ m`, they agree on the first `i + 1` branch bits: the other route is
at the same node of layer `i` and takes the same branch.  So in the tree layers the only
signatures that disclose a point on the target's sibling chain are the ones still on its
route, taking its step. -/
theorem same_sibling_tree (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ)
    (hi : 2 ^ (i + 1) ≤ m) (h : sibling m b i = sibling m t i) : ∀ l < i + 1, b l = t l := by
  have hf := tree_inj m h2 (flip b i) (flip t i) (i + 1) hi h
  intro l hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h1 | h1
  · have := hf l hl
    rwa [flip_below b i l h1, flip_below t i l h1] at this
  · have := hf i (Nat.lt_succ_self i)
    unfold flip at this
    simp only [↓reduceIte] at this
    rw [h1]
    cases hb : b i <;> cases ht : t i <;> simp_all

/-- **Who makes a sibling fully computable in the tree.**  If a route stands on the target's
sibling at layer `i + 1` and `2 ^ (i + 1) ≤ m`, it shares the target's first `i` bits and takes
the other branch at layer `i`: it was on the target's route and has just left it. -/
theorem on_sibling_tree (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ)
    (hi : 2 ^ (i + 1) ≤ m) (h : shift m b (i + 1) = sibling m t i) :
    (∀ l < i, b l = t l) ∧ b i ≠ t i := by
  have hf := tree_inj m h2 b (flip t i) (i + 1) hi h
  constructor
  · intro l hl
    have := hf l (Nat.lt_succ_of_lt hl)
    rwa [flip_below t i l hl] at this
  · have := hf i (Nat.lt_succ_self i)
    unfold flip at this
    simp only [↓reduceIte] at this
    rw [this]
    cases t i <;> simp

/-- Residues: among `0, …, N - 1` at most `⌈N / m⌉` are congruent to `r` modulo `m`. -/
theorem card_modEq_le (N r : ℕ) (hm : 0 < m) :
    ((range N).filter fun n => n ≡ r [MOD m]).card ≤ (N + m - 1) / m := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hm r, Nat.le_div_iff_mul_le hm]
  have hN := Nat.div_add_mod N m
  have hlt := Nat.mod_lt N hm
  set q := N / m with hq
  split_ifs with h
  · have e : (q + 1) * m = m * q + m := by ring
    rw [e]; omega
  · have e : (q + 0) * m = m * q := by ring
    rw [e]; omega

/-- **Weight of a signature nothing is known about.**  Among the `2 ^ i` possible prefixes at
most `⌈2 ^ i / m⌉` put a route at a given node of layer `i`. -/
theorem card_prefix_at_node_le (hm : 0 < m) (i r : ℕ) :
    ((range (2 ^ i)).filter fun n => n ≡ r [MOD m]).card ≤ (2 ^ i + m - 1) / m :=
  card_modEq_le m (2 ^ i) r hm

end RingCert.TreeTop
