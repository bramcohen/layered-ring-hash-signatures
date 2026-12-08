#!/usr/bin/env python3
"""Could the ring replace the few-time signature of the leading shrincspl.us entry?

The leader (S = 2824 bytes, see golf/LEADER.md) spends on its BGS few-time signature:
  51 node values in the signature, 573,214 compressions per signing attempt,
  525 compressions in verification,
and certifies a mean coverage of 2^-112.9 for a fresh digest, at a mean load of 5.28
signatures per bottom position (2^40 + 2^32 signatures over 209,076,912,225 positions).

This script searches ring parameters under the same three budgets and the same load, using
the layer-by-layer count of ring_exact.py (approximate, unproven), and reports the fewest
node values that reach the same coverage.  Every hash call is one compression, as in the
competition's cost model.
"""
import sys, os, time
from math import log2, lgamma, log, exp, sqrt
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from ring_exact import RingExact

LAM = (2**40 + 2**32 + 2**21) / 209_076_912_225      # mean signatures per position
LEADER = dict(values=51, sign=573_214, verify=525, bits=112.904)
QG = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 32, 40, 48, 64, 80, 96, 128, 160]
QS = np.arange(1, 161)
NMAX = int(os.environ.get('NMAX', '2'))

# Shorter hypertree: halving the leaves of a bottom tree doubles the load, frees the
# compressions of half a tree for the few-time signature, and removes one authentication node
# (15.9 bytes) and one verification compression.  The leader's layers 0 and 1 have 992 leaves
# of 941 compressions each.
HALVINGS = [(0, 0), (1, 496 * 941 + 496), (2, 2 * (496 * 941 + 496)), (3, 2 * (496 * 941 + 496) + 248 * 941 + 248)]


def pmf(lam):
    return np.array([exp(-lam + q * log(lam) - lgamma(q + 1)) for q in QS])


def order2(p):
    x, n = 2, 1
    while x != 1:
        x = x * 2 % p; n += 1
    return n


def good_prime_below(n):
    p = n - 1
    while True:
        if p % 2 and all(p % d for d in range(3, int(sqrt(p)) + 1, 2)) and order2(p) == p - 1:
            return p
        p -= 1


WIDTHS = sorted({good_prime_below(int(2**(k / 4)) + 1) for k in range(32, 53)})   # 256 .. 8192


def scan(code):
    c, g, E = code
    try:
        X = RingExact(WIDTHS[0], c, g, E, nmax=NMAX, shared=True)
    except Exception:
        return []
    out = []
    for m in WIDTHS:
        k = (m - 1).bit_length()
        ngs = set(range(4, 90 // g + 1))
        cols = {ng: [] for ng in ngs}
        for q in QG:
            cov = X.coverage(q, ngs, m)
            for ng in ngs:
                cols[ng].append(cov[ng])
        for ng in ngs:
            col = np.array(cols[ng])
            if not (col > 0).all():
                continue
            D = ng * g - 1
            lc = np.interp(QS, QG, np.log2(col)).astype(np.float32)
            build = m * (c + 2) + D * m * (c + 1) + (m - 1)
            verify = 2 + ng * E + D * (c + 1) + 1 + k
            out.append((k + D + 1, build, verify, lc, m, D, c, g, E, X.N))
    return out


if __name__ == '__main__':
    # a modest grid and few workers: each worker holds the transfer matrices of one depth code
    codes = [(c, g, E) for c in range(3, 10) for g in (4, 5, 6)
             for E in range(max(2, g * c // 4), min(18, g * c * 5 // 8) + 1)]
    t = time.time()
    import pickle
    cache = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'ring_scan_cache_n{NMAX}.pkl')
    if os.path.exists(cache):
        res = pickle.load(open(cache, 'rb'))
    else:
        with Pool(int(os.environ.get('PROCS', '6'))) as pool:
            res = [x for part in pool.map(scan, codes) for x in part]
        pickle.dump(res, open(cache, 'wb'))
    print(f'{len(codes)} depth codes x {len(WIDTHS)} widths, {len(res)} rings, {time.time() - t:.0f}s; '
          f'count with {NMAX} tracked (approximate, unproven)')
    print(f"leader: 2824 bytes; its BGS has {LEADER['values']} values, sign {LEADER['sign']:,}, "
          f"verify {LEADER['verify']}, {LEADER['bits']} bits at mean load {LAM:.2f}")
    print('ring in its place, same hypertree otherwise; size counts 16 bytes per ring value and '
          '15.9 per authentication node')
    for t_, saved in HALVINGS:
        lam = LAM * 2**t_
        P = pmf(lam)
        # loads above 160 signatures: summed directly, not as 1 - sum (which rounds at 2^-53)
        tailmass = sum(exp(-lam + q * log(lam) - lgamma(q + 1)) for q in range(161, 400))
        best = None
        for r in res:
            K, build, verify, lc, m = r[0], r[1], r[2], r[3], r[4]
            if (lam + 4 * sqrt(lam)) / m > 0.15 or build > LEADER['sign'] + saved:
                continue
            # the verification cap shrinks with the signature: 13 compressions per 16 bytes
            dS = 15.9 * t_ + 16.0 * (LEADER['values'] - K)
            if verify > LEADER['verify'] - t_ - 0.8203 * (dS - t_ * 0) + t_ * 0:
                continue
            bits = -log2(float((P * 2.0**lc.astype(np.float64)).sum()) + tailmass)
            if bits < LEADER['bits']:
                continue
            cand = (K, -bits, r)
            if best is None or cand[:2] < best[:2]:
                best = cand
        print(f'\n{t_} halvings: mean load {lam:.1f}, few-time signing budget {LEADER["sign"] + saved:,}')
        if best is None:
            print('   no ring reaches the coverage within the budgets')
            continue
        K, nb, r = best
        dS = 15.9 * t_ + 16.0 * (LEADER['values'] - K)
        print(f'   {K} values, {-nb:.2f} bits, sign {r[1]:,}, verify {r[2]}  m={r[4]} D={r[5]} c={r[6]} g={r[7]} E={r[8]}')
        print(f'   projected signature: about {2824 - dS:.0f} bytes ({-dS:+.0f} against the leader)')
