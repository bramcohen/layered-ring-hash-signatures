import RingCert
#print axioms RingCert.pattern_eq_of_le_of_sum_eq
#print axioms RingCert.abs_sum_pow_le
#print axioms RingCert.no_early_return
#print axioms RingCert.no_early_return_zmod
#print axioms RingCert.card_at_node
#print axioms RingCert.Known.mono
#print axioms RingCert.Covered.mono
-- the widths used in the paper: no return within 7 (m = 1019) and 11 (m = 16381) layers
example : (4 + 1) * 2 ^ 7 ≤ 1019 := by norm_num
example : (4 + 1) * 2 ^ 11 ≤ 16381 := by norm_num
#print axioms RingCert.signed_bits_injective
#print axioms RingCert.leave_distance
#print axioms RingCert.two_mul_offset_succ
