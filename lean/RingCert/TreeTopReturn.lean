import RingCert.TreeTopExplain

/-!
# The tree-top ring: a signature that leaves the route stays away (Lemma N)

`delta b t i` is the difference of the `i`-bit prefixes of a signature `b` and the target `t`,
as an integer.  It doubles at every layer and changes by the difference of the two branch
bits:  `delta (i + 1) = 2 * delta i + (bit b i - bit t i)`.

* `onroute_iff_delta` : the signature is on the target's node at layer `i` iff `m ∣ delta i`.
* `beside_iff_delta` : it is beside the route there iff `m ∣ 2 * delta i - s`, with `s = 1`
  if the target's bit is `0` and `s = -1` if it is `1`.
* `delta_after_leave` : if the two take different branches at layer `j`, then `n ≥ 1` layers
  later `delta (j + n) = 2 ^ n * delta j + E` with `1 ≤ |E| ≤ 2 ^ n - 1`.
* `no_return_after_leave` : a signature that was on the route at layer `j` and left it there
  is not on the route at layer `j + n` while `2 ^ n ≤ m`.
* `no_beside_after_leave` : nor is it beside the route there while `2 ^ (n + 1) ≤ m`.

This is the quarantine the coverage bound uses (`G1` layers), stated for prefixes and with no
case analysis on how the signature left.
-/

namespace RingCert.TreeTop

variable {m : ℕ}

/-- A branch bit as an integer. -/
def bitz (b : ℕ → Bool) (i : ℕ) : ℤ := if b i then 1 else 0

/-- Difference of the `i`-bit prefixes of two routes. -/
def delta (b t : ℕ → Bool) (i : ℕ) : ℤ := (pre b i : ℤ) - (pre t i : ℤ)

theorem bitz_sub_abs_le (b t : ℕ → Bool) (i : ℕ) : |bitz b i - bitz t i| ≤ 1 := by
  unfold bitz
  cases b i <;> cases t i <;> simp

theorem bitz_sub_abs_eq (b t : ℕ → Bool) (i : ℕ) (h : b i ≠ t i) : |bitz b i - bitz t i| = 1 := by
  unfold bitz
  cases hb : b i <;> cases ht : t i <;> simp_all

theorem delta_succ (b t : ℕ → Bool) (i : ℕ) :
    delta b t (i + 1) = 2 * delta b t i + (bitz b i - bitz t i) := by
  unfold delta bitz
  simp only [pre]
  cases b i <;> cases t i <;> push_cast <;> ring

/-- On the target's node at layer `i` iff `m` divides the prefix difference. -/
theorem onroute_iff_delta (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    shift m b i = shift m t i ↔ (m : ℤ) ∣ delta b t i := by
  rw [same_node_iff m h2, Nat.modEq_iff_dvd]
  unfold delta
  rw [dvd_sub_comm]

/-- **After leaving, the prefix difference is a nonzero number below `2 ^ n`, up to a multiple
of `2 ^ n * delta j`.** -/
theorem delta_after_leave (b t : ℕ → Bool) (j : ℕ) (hne : b j ≠ t j) :
    ∀ n, 1 ≤ n → ∃ E : ℤ, delta b t (j + n) = 2 ^ n * delta b t j + E ∧ 1 ≤ |E| ∧ |E| ≤ 2 ^ n - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨bitz b j - bitz t j, ?_, ?_, ?_⟩
    · rw [delta_succ]; ring
    · rw [bitz_sub_abs_eq b t j hne]
    · rw [bitz_sub_abs_eq b t j hne]; norm_num
  | succ n hn ih =>
    obtain ⟨E, hE, hlo, hhi⟩ := ih
    refine ⟨2 * E + (bitz b (j + n) - bitz t (j + n)), ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc, delta_succ, hE, pow_succ]; ring
    · have hε := bitz_sub_abs_le b t (j + n)
      rcases abs_cases E with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (bitz b (j + n) - bitz t (j + n)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (2 * E + (bitz b (j + n) - bitz t (j + n))) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
      rw [h5] <;> rw [h1] at hlo <;> rw [h3] at hε <;> linarith
    · have hε := bitz_sub_abs_le b t (j + n)
      have hp : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [hp]
      rcases abs_cases E with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (bitz b (j + n) - bitz t (j + n)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (2 * E + (bitz b (j + n) - bitz t (j + n))) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
      rw [h5] <;> rw [h1] at hhi <;> rw [h3] at hε <;> linarith

/-- A nonzero integer of absolute value below `m` is not a multiple of `m`. -/
theorem not_dvd_of_abs_lt {m : ℕ} {E : ℤ} (hlo : 1 ≤ |E|) (hhi : |E| < m) : ¬ (m : ℤ) ∣ E := by
  intro hd
  have hne : E ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlo
    exact absurd hlo (by norm_num)
  have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
  omega

/-- **No return to the route.**  A signature on the target's node at layer `j` that takes the
other branch there is not on the target's node at layer `j + n`, for `1 ≤ n` and `2 ^ n ≤ m`. -/
theorem no_return_after_leave (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (j n : ℕ)
    (hon : shift m b j = shift m t j) (hne : b j ≠ t j) (hn : 1 ≤ n) (hm : 2 ^ n ≤ m) :
    shift m b (j + n) ≠ shift m t (j + n) := by
  intro h
  rw [onroute_iff_delta h2] at h hon
  obtain ⟨E, hE, hlo, hhi⟩ := delta_after_leave b t j hne n hn
  rw [hE] at h
  have hE' : (m : ℤ) ∣ E := (dvd_add_right (Dvd.dvd.mul_left hon _)).mp h
  have hlt : |E| < (m : ℤ) := by
    have : ((2 : ℤ) ^ n) ≤ (m : ℤ) := by exact_mod_cast hm
    linarith
  exact not_dvd_of_abs_lt hlo hlt hE'

theorem two_pow_mul_cancel (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (i : ℕ) (x y : ZMod m) :
    (2 : ZMod m) ^ i * x = 2 ^ i * y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => offset m i * z) h
    simp only [← mul_assoc] at this
    rwa [mul_comm (offset m i) (2 ^ i), two_pow_mul_offset m h2 i, one_mul, one_mul] at this
  · intro h
    rw [h]

/-- One offset above the target's node iff `m ∣ 2 * delta - 1`. -/
theorem above_iff_delta (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    shift m b i = shift m t i + offset m i ↔ (m : ℤ) ∣ 2 * delta b t i - 1 := by
  rw [← two_pow_mul_cancel h2 i, mul_add, shift_eq m h2 b i, shift_eq m h2 t i,
    two_pow_mul_offset m h2 i, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold delta
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- One offset below the target's node iff `m ∣ 2 * delta + 1`. -/
theorem below_iff_delta (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    shift m b i + offset m i = shift m t i ↔ (m : ℤ) ∣ 2 * delta b t i + 1 := by
  rw [← two_pow_mul_cancel h2 i, mul_add, shift_eq m h2 b i, shift_eq m h2 t i,
    two_pow_mul_offset m h2 i, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold delta
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- Beside the route at layer `i` iff `m ∣ 2 * delta i - s`, where `s = 1` if the target's bit
there is `0` and `s = -1` if it is `1`. -/
theorem beside_iff_delta (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool) (i : ℕ) :
    Beside m b t i ↔ (m : ℤ) ∣ 2 * delta b t i - (if t i then -1 else 1) := by
  unfold Beside
  rw [above_iff_delta h2, below_iff_delta h2]
  cases ht : t i
  · simp
  · simp only [Bool.true_eq_false, false_and, true_and, false_or, ↓reduceIte, sub_neg_eq_add]

/-- **Nor beside it.**  A signature on the target's node at layer `j` that takes the other
branch there is not beside the route at layer `j + n`, for `1 ≤ n` and `2 ^ (n + 1) ≤ m`.  So
it can neither disclose the target's sibling nor step onto the route for that long. -/
theorem no_beside_after_leave (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (b t : ℕ → Bool)
    (j n : ℕ) (hon : shift m b j = shift m t j) (hne : b j ≠ t j) (hn : 1 ≤ n)
    (hm : 2 ^ (n + 1) ≤ m) : ¬ Beside m b t (j + n) := by
  intro h
  rw [beside_iff_delta h2] at h
  rw [onroute_iff_delta h2] at hon
  obtain ⟨E, hE, hlo, hhi⟩ := delta_after_leave b t j hne n hn
  rw [hE] at h
  have hpm : ((2 : ℤ) ^ (n + 1)) ≤ (m : ℤ) := by exact_mod_cast hm
  have hp : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  -- the part that is not a multiple of `m`
  have key : ∀ s : ℤ, |s| = 1 → (m : ℤ) ∣ 2 * (2 ^ n * delta b t j + E) - s → False := by
    intro s hs hd
    have hsplit : 2 * (2 ^ n * delta b t j + E) - s = 2 * 2 ^ n * delta b t j + (2 * E - s) := by
      ring
    rw [hsplit] at hd
    have hd' : (m : ℤ) ∣ 2 * E - s := (dvd_add_right (Dvd.dvd.mul_left hon _)).mp hd
    have h1 : 1 ≤ |2 * E - s| := by
      rcases abs_cases E with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases s with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rcases abs_cases (2 * E - s) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
      rw [a3] <;> rw [a1] at hlo <;> rw [a2] at hs <;> linarith
    have h2' : |2 * E - s| < (m : ℤ) := by
      rcases abs_cases E with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases s with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rcases abs_cases (2 * E - s) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
      rw [a3] <;> rw [a1] at hhi <;> rw [a2] at hs <;> linarith
    exact not_dvd_of_abs_lt h1 h2' hd'
  cases ht : t (j + n)
  · rw [ht] at h
    exact key 1 (by norm_num) (by simpa using h)
  · rw [ht] at h
    exact key (-1) (by norm_num) (by simpa using h)

/-! ## How likely a signature is to be at a given node later (Lemma R, counting form) -/

/-- The prefix after `j + L` bits is the prefix after `j` bits, shifted, plus the `L`-bit
prefix of the remaining bits. -/
theorem pre_add (b : ℕ → Bool) (j L : ℕ) :
    pre b (j + L) = 2 ^ L * pre b j + pre (fun l => b (j + l)) L := by
  induction L with
  | zero => simp [pre]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [pre]
    rw [ih, pow_succ]
    ring

/-- **Lemma R, counting form.**  Fix a signature's first `j` bits (prefix `P0`) and let its
next `L` bits range over all `2 ^ L` values `v`.  For any node `w` of layer `j + L`, at most
`⌈2 ^ L / m⌉` of them put the signature there.  (By `shift_eq` the signature is at the node
`x` of that layer iff `2 * prefix = 2 ^ (j + L) * x`; `w` stands for the right-hand side.)

This holds for every choice of the target and of everything else, so it is the worst-case
weight `m * ⌈2 ^ L / m⌉ / 2 ^ L` (in units of `1 / m`) that the coverage bound charges a
signature which last acted `L` layers ago. -/
theorem card_at_node_le (h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1) (hm : 0 < m) (L P0 : ℕ)
    (w : ZMod m) :
    ((Finset.range (2 ^ L)).filter
      fun v => (2 : ZMod m) * ((2 ^ L * P0 + v : ℕ) : ZMod m) = w).card ≤ (2 ^ L + m - 1) / m := by
  by_cases hne : ∃ v0, v0 ∈ (Finset.range (2 ^ L)).filter
      fun v => (2 : ZMod m) * ((2 ^ L * P0 + v : ℕ) : ZMod m) = w
  · obtain ⟨v0, hv0⟩ := hne
    have h0 := (Finset.mem_filter.mp hv0).2
    have hsub : ((Finset.range (2 ^ L)).filter
        fun v => (2 : ZMod m) * ((2 ^ L * P0 + v : ℕ) : ZMod m) = w) ⊆
        (Finset.range (2 ^ L)).filter fun v => v ≡ v0 [MOD m] := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      have e : (2 : ZMod m) * ((2 ^ L * P0 + v : ℕ) : ZMod m) =
          2 * ((2 ^ L * P0 + v0 : ℕ) : ZMod m) := by rw [hv.2, h0]
      have e' := congrArg (fun z => (2 : ZMod m)⁻¹ * z) e
      simp only [← mul_assoc] at e'
      rw [mul_comm ((2 : ZMod m)⁻¹) 2, h2, one_mul, one_mul, ZMod.natCast_eq_natCast_iff] at e'
      exact Nat.ModEq.add_left_cancel' _ e'
    exact le_trans (Finset.card_le_card hsub) (card_modEq_le m (2 ^ L) v0 hm)
  · have hempty : ((Finset.range (2 ^ L)).filter
        fun v => (2 : ZMod m) * ((2 ^ L * P0 + v : ℕ) : ZMod m) = w) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      exact hne ⟨v, hv⟩
    rw [hempty]
    simp

end RingCert.TreeTop
