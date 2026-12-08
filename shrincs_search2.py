#!/usr/bin/env python3
"""Joint search, version 2: as shrincs_search.py, with a wider hypertree space.

New here:
  * layers of unequal height (h need not be a multiple of the layer count),
  * WOTS+C target sum free (off-centre sums make verification cheaper for more grinding),
    on top of the zero chains of version 1.
Usage: python3 shrincs_search2.py /path/to/SPHINCS-Parameters [budget_factor]
"""
import sys
import numpy as np
import shrincs_search as S
M = S.M
N = 16


def tree_cost(hp, l, w):
    return 2**hp * (l * M.C_PRF + l * (w - 1) * M.C_TH1 + M.compute_th(l)) + (2**hp - 1) * M.C_TH2


def heights(h, d):
    q, rem = divmod(h, d)
    return [q + 1] * rem + [q] * (d - rem)


def ht_tw(h, d, w):
    hs = heights(h, d)
    l = M.wots_len(w)
    thl = M.compute_th(l)
    size = d * l * N + h * N + M.R_SIZE
    sg = sum(tree_cost(x, l, w) for x in hs) - (M.wots_tw_mean_steps(w, 1) + thl + hs[0])
    sv = M.wots_tw_mean_steps(w, d) + d * thl + h
    return size, sg, sv


def ht_wc(h, d, w, zc, s):
    hs = heights(h, d)
    l = M.wots_len1(w) - zc
    cnt = S.wotsc_count(w, zc, s)
    if cnt == 0:
        return None
    attempts = -(-2**128 // cnt)
    thl = M.compute_th(l)
    verify = ((w - 1) * l - s) + M.C_TH1C + thl
    size = d * (l * N + M.C_SIZE) + h * N + M.R_SIZE
    sg = sum(tree_cost(x, l, w) for x in hs) + d * attempts - verify - hs[0]
    sv = d * verify + h
    return size, sg, sv


def ht_options(h, budget, fixed=None):
    tw, wc = [], []
    for d in range(1, min(h, 25) + 1):
        if -(-h // d) > 24:
            continue
        for w in (4, 16, 32, 64, 128, 256):
            if fixed and (d, w) != fixed:
                continue
            s, g, v = ht_tw(h, d, w)
            if g <= budget:
                tw.append((s, g, v, ('WOTS-TW', h, d, w)))
            l1 = M.wots_len1(w)
            # More zero chains can lower the build cost, even if no sum fits at the current zc.
            for zc in range(0, 9):
                if zc >= l1 - 2:
                    break
                mid = S.wotsc_target(w, zc)
                top = (l1 - zc) * (w - 1)
                if M.wots_pad_bits(w):
                    top -= 2**M.wots_pad_bits(w) - 1
                for i in range(0, 25):
                    s_t = mid + (top - mid) * i // 32
                    r = ht_wc(h, d, w, zc, s_t)
                    if r is None or r[1] > budget:
                        break
                    wc.append(r + (('WOTS+C', h, d, w, zc, s_t),))
    return tw, wc


def pareto(opts):
    """Drop options another one beats or matches in size, signing and verification."""
    opts = sorted(opts, key=lambda o: (o[0], o[1], o[2]))
    keep = []
    for o in opts:
        if not any(k[1] <= o[1] and k[2] <= o[2] for k in keep):
            keep.append(o)
    return keep


def main(fixed=None):
    factor = S.BUDGET_FACTOR
    base = M.spx_metrics(**S.BIP)
    budget = factor * base['sg']
    # check: equal-height, centred case reproduces the repository's hypertree
    for (h, d, w) in [(45, 5, 16), (40, 4, 256), (42, 6, 64)]:
        assert ht_wc(h, d, w, 0, M.SWN[w]) == S.hypertree(h, d, w, 0)
        assert ht_tw(h, d, w) == S.hypertree(h, d, w)
    bgs = S.bgs_options(budget)
    res = {}
    for h in range(24, 73):
        tw, wc = ht_options(h, budget)
        if not tw and not wc:
            continue
        tw, wc = pareto(tw), pareto(wc)
        fors = S.fors_options(h, budget)
        pors = S.pors_options(h, budget, ks=range(4, 33), a_range=range(3, 19))
        fams = {'A standard parts (WOTS-TW + FORS)': (tw, [o for o in fors if o[3][3] == 0]),
                'B WOTS+C + FORS with zero bits': (wc, fors),
                'C WOTS+C + PORS+FP': (wc, pors),
                'D WOTS+C + BGS-CC': (wc, bgs.get(h, []))}
        for name, (a_, b_) in fams.items():
            for cap_name, cap in (('any verify', None), ('verify <= BIP', base['sv'])):
                r = S.best_pair(a_, b_, budget, cap)
                if r and ((name, cap_name) not in res or r[:2] < res[name, cap_name][:2]):
                    res[name, cap_name] = r
        print('h', h, len(tw), len(wc), file=sys.stderr, flush=True)
    print(f"BIP: {base['size'] + 1} B, sign {base['sg']:,}, verify {base['sv']:,}; budget {factor}x")
    for cap_name in ('verify <= BIP', 'any verify'):
        print(f"=== {cap_name} ===")
        for (name, cn), r in sorted(res.items()):
            if cn == cap_name:
                print(f"{name}\n   size {r[0]} B  sign {r[1] / base['sg']:.2f}x  verify {r[2] / base['sv']:.2f}x "
                      f"({r[2]:,} C)\n   hypertree {r[3]}\n   bottom key {r[4]}")


if __name__ == '__main__':
    main()
