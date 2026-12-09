import sys, time
from math import exp, fsum, log2
import shrincs_search as S
import shrincs_search2 as S2
M = S.M
# 1. SLH-DSA-128s at 2^64 (repo/security.sage reference case) -- temporarily switch budget
S.Q_LOG2 = 64; S._PMF_CACHE.clear()
print('128s security bits @2^64:', round(S.cover_bits(63, lambda r: S.ln_cov_fors(r, 14, 12)), 2))
# paper table 1: PORS+FP 128s t=14*2^12,k=14, cover>=128 at h=63, Q=2^64
t = 14 * 2**12
print('PORS+FP 128s coarse bits:', round(S.cover_bits(63, lambda r: S.ln_cov_pors(r, 14, t)), 2))
S.Q_LOG2 = 40; S._PMF_CACHE.clear()
# Check the h=28 binomial window across the old r=4000 arithmetic switch.
# Reference values use an exact integer binomial coefficient and 75-digit Decimal.
pmf = dict(S.pmf_rows(28))
for r, expected in [(3999, -6.223594246402307), (4000, -6.199877719696770),
                    (4096, -5.077841959753742)]:
    assert abs(pmf[r] - expected) < 1e-9, (r, pmf[r], expected)
assert abs(fsum(exp(lp) for lp in pmf.values()) - 1) < 1e-9

# 2. BIP baseline
b = M.spx_metrics(45, 5, 10, 13, 16)
print('BIP', b, 'bits', round(S.cover_bits(45, lambda r: S.ln_cov_fors(r, 10, 13)), 3))
print('128s size', M.spx_metrics(63, 7, 14, 12, 16)['size'])
# 3. octopus: paper says tau = 3.66e-4 at mmax = 135 for t=14*2^12, k=14
t0 = time.time()
rows = S.octopus_cdf(t, 14)
print('octopus tau(mmax=135):', [p for m, p, _ in rows if m == 135], 'secs', round(time.time() - t0, 2))
# 4. hypertree: my zc=0 version equals the repo's
for (h, d, w) in [(45, 5, 16), (40, 4, 256), (44, 4, 32), (48, 6, 64), (40, 5, 128)]:
    mine = S.hypertree(h, d, w, 0)
    ref = M.hypertree_metrics(h, d, w, M.SWN[w])
    assert mine == (ref['size'], ref['sg'] - 7, ref['sv'] - 4), (mine, ref)
print('hypertree zc=0 matches repo')
# A shorter WOTS+C key can fit the signing budget after the full-length key misses it.
budget = b['sg']
shorter = S.hypertree(36, 4, 32, 1)
assert shorter[1] <= budget < S.hypertree(36, 4, 32, 0)[1]
_, wc = S2.ht_options(36, budget, fixed=(4, 32))
assert shorter + (('WOTS+C', 36, 4, 32, 1, S.wotsc_target(32, 1)),) in wc
# 5. FORS+C equivalence: repo W+C_F+C (h,d,k,a,w) vs mine WC0 + FORS(k-1,a,z=a)
ref = M.scheme_metrics('W+C_F+C', 45, 5, 10, 13, 16, 240)
hs, hg, hv = S.hypertree(45, 5, 16, 0)
k, a = 9, 13
mine_size = hs + 16 * k * (a + 1)
mine_sg = hg + k * (3 * 2**a - 1) + M.compute_th(k) + 7 * 2**a
print('F+C repo', ref['size'], ref['sg'], ref['sv'], ' mine', mine_size, mine_sg, 4 + hv + k + k*a + M.compute_th(k))
# 6. WOTS+C attempts
for w in (16, 256):
    for zc in (0, 1, 2, 3):
        s = S.wotsc_target(w, zc)
        print('w', w, 'zc', zc, 'S', s, 'attempts', -(-2**128 // S.wotsc_count(w, zc, s)))
t0 = time.time(); S.octopus_cdf(32 * 2**18, 32); print('big octopus secs', round(time.time() - t0, 2))
