import Mathlib

/-!
# Layered-ring few-time signature: lemmas behind the coverage bound

These are the combinatorial facts that `ring_bound.py` relies on and that do not depend on
any numerical computation.  See `BOUND.md` in the analysis repository for how they are used.

* `pattern_eq_of_le_of_sum_eq` : the fixed-sum rule.  A depth pattern that is coordinatewise
  below another pattern with the same sum is that pattern.  So one earlier signature opens
  only its own pattern in a block.
* `abs_sum_pow_le` : a sum of `ε k * 2 ^ k`, `k = 1 .. G - 1`, with `ε k ∈ {-1, 0, 1}`, is at
  most `2 ^ G - 2` in absolute value.
* `no_early_return` : Lemma N in integers.  A signature that is `κ * 2 ^ G` final offsets
  from the target's route and moves relative to it by `ε k * 2 ^ k` final offsets per layer
  is not within one final offset of the route after `G - 1` layers, as long as
  `(κ + 1) * 2 ^ G ≤ m`.
* `no_early_return_zmod` : the same statement for node indices modulo `m`.
* `signed_bits_injective` : different branch-bit patterns put a signature at different
  integer distances from the route, the fact behind the late-return weight.
-/

namespace RingCert

open Finset

/-- **Fixed-sum rule.**  If `e ≤ d` coordinatewise and the sums agree, then `e = d`. -/
theorem pattern_eq_of_le_of_sum_eq {g : ℕ} (e d : Fin g → ℕ)
    (hle : ∀ i, e i ≤ d i) (hsum : ∑ i, e i = ∑ i, d i) : e = d := by
  funext i
  by_contra hne
  have hlt : e i < d i := lt_of_le_of_ne (hle i) hne
  have : ∑ j, e j < ∑ j, d j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

/-- A signed sum of the powers `2 ^ 1, …, 2 ^ (G - 1)` is at most `2 ^ G - 2` in size. -/
theorem abs_sum_pow_le (G : ℕ) (hG : 1 ≤ G) (ε : ℕ → ℤ) (hε : ∀ k, |ε k| ≤ 1) :
    |∑ k ∈ Ico 1 G, ε k * 2 ^ k| ≤ 2 ^ G - 2 := by
  induction G, hG using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have h1 : |ε n * 2 ^ n| ≤ 2 ^ n := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ n)]
      have := hε n
      have hp : (0 : ℤ) ≤ 2 ^ n := by positivity
      nlinarith
    have h2 := abs_add_le (∑ k ∈ Ico 1 n, ε k * 2 ^ k) (ε n * 2 ^ n)
    have h3 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    linarith

/-- **Lemma N (no early return), integer form.**

`κ * 2 ^ G` is the distance from the route, in units of the offset `G` layers later, of a
signature that has just left the route (`κ = 1`), helped from beside it (`κ ≤ 2`) or taken part
in making a sibling computable (`κ ≤ 4`).  Each layer in between moves it by `ε k * 2 ^ k`
units relative to the route, `ε k ∈ {-1, 0, 1}`.  To act on the route again it would have to be
`w ∈ {-1, 0, 1}` units from it, modulo the ring width `m`.  That is impossible while
`(κ + 1) * 2 ^ G ≤ m`. -/
theorem no_early_return (m G κ : ℕ) (hG : 1 ≤ G) (hκ : 1 ≤ κ) (hm : (κ + 1) * 2 ^ G ≤ m)
    (ε : ℕ → ℤ) (hε : ∀ k, |ε k| ≤ 1) (w : ℤ) (hw : |w| ≤ 1) :
    ¬ ((m : ℤ) ∣ (κ : ℤ) * 2 ^ G + ∑ k ∈ Ico 1 G, ε k * 2 ^ k - w) := by
  have hs := abs_sum_pow_le G hG ε hε
  set s := ∑ k ∈ Ico 1 G, ε k * 2 ^ k with hsdef
  have hP : (2 : ℤ) ≤ 2 ^ G := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) hG
  have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
  have hm' : ((κ : ℤ) + 1) * 2 ^ G ≤ m := by exact_mod_cast hm
  have hs' := abs_le.mp hs
  have hw' := abs_le.mp hw
  have hkP : (2 : ℤ) ^ G ≤ κ * 2 ^ G := by nlinarith
  intro hdiv
  have hpos : (0 : ℤ) < (κ : ℤ) * 2 ^ G + s - w := by linarith [hs'.1, hw'.2]
  have hlt : (κ : ℤ) * 2 ^ G + s - w < m := by nlinarith [hs'.2, hw'.1]
  exact absurd (Int.le_of_dvd hpos hdiv) (not_le.mpr hlt)

/-- **Lemma N for node indices.**  `u` is the offset of the layer where the signature would
act again; it is a unit because `m` is odd and offsets are powers of `1/2`.  The signature's
distance from the route there is `u * (κ * 2 ^ G + Σ ε k * 2 ^ k)`; it is not `0`, `u` or `-u`. -/
theorem no_early_return_zmod (m G κ : ℕ) (hG : 1 ≤ G) (hκ : 1 ≤ κ)
    (hm : (κ + 1) * 2 ^ G ≤ m) (ε : ℕ → ℤ) (hε : ∀ k, |ε k| ≤ 1)
    (u : ZMod m) (hu : IsUnit u) (w : ℤ) (hw : |w| ≤ 1) :
    u * (((κ : ℤ) * 2 ^ G + ∑ k ∈ Ico 1 G, ε k * 2 ^ k : ℤ) : ZMod m) ≠ u * ((w : ℤ) : ZMod m) := by
  intro h
  have h' := hu.mul_left_cancel h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have hneg : (m : ℤ) ∣ (κ : ℤ) * 2 ^ G + ∑ k ∈ Ico 1 G, ε k * 2 ^ k - w := by
    have := dvd_neg.mpr h'
    simpa [neg_sub] using this
  exact no_early_return m G κ hG hκ hm ε hε w hw hneg

/-- **Distinct positions (behind Lemma R).**  Between two layers `L` apart, a signature's
position relative to the target's route changes by `Σ c k * s k * 2 ^ k`, where `c k ∈ {0, 1}`
records whether its branch bit differs from the target's at that layer and `s k = ±1` is fixed
by the target.  Different bit patterns give different integers.  So at most
`⌈2 ^ L / m⌉` of the `2 ^ L` patterns land on any one node. -/
theorem signed_bits_injective (L : ℕ) (s c c' : ℕ → ℤ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (hc : ∀ k, c k = 0 ∨ c k = 1) (hc' : ∀ k, c' k = 0 ∨ c' k = 1)
    (h : ∑ k ∈ range L, c k * s k * 2 ^ k = ∑ k ∈ range L, c' k * s k * 2 ^ k) :
    ∀ k < L, c k = c' k := by
  induction L generalizing s c c' with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e : ∀ d : ℕ → ℤ, ∑ k ∈ range n, d (k + 1) * s (k + 1) * 2 ^ (k + 1)
        = 2 * ∑ k ∈ range n, d (k + 1) * s (k + 1) * 2 ^ k := by
      intro d
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e c, e c'] at h
    simp only [pow_zero, mul_one] at h
    have h0 : c 0 = c' 0 := by
      rcases hc 0 with a | a <;> rcases hc' 0 with b | b <;> rcases hs 0 with d | d <;>
        rw [a, b, d] at h <;> rw [a, b] <;> first | rfl | omega
    have h2 : ∑ k ∈ range n, c (k + 1) * s (k + 1) * 2 ^ k
        = ∑ k ∈ range n, c' (k + 1) * s (k + 1) * 2 ^ k := by
      rw [h0] at h
      linarith
    intro k hk
    cases k with
    | zero => exact h0
    | succ j =>
      exact ih (fun k => s (k + 1)) (fun k => c (k + 1)) (fun k => c' (k + 1))
        (fun k => hs (k + 1)) (fun k => hc (k + 1)) (fun k => hc' (k + 1)) h2 j (by omega)

end RingCert
