#!/usr/bin/env python3
"""Parameter search for the tree-top ring driven by the final signature size.

Stage A scans ring parameters and records, for each, the values in the signature, the build and
verify compressions and the coverage curve by number of signatures.  The curve is the fast
count with two tracked signatures minus an offset: MODE=truth uses the offset to the best
estimate of the truth, MODE=bound the offset to the lighter bound (treetop_light.py), both
measured on the sets where they exist.  Either way it is a stand-in, not a bound.
Stage B keeps the candidates not beaten on all of (values, build, verify, average coverage).
Stage C runs size_model.optimize on each (Winternitz layers and gate re-tuned around it).

Finalists should then be given a real curve by treetop_light.py and re-scored.

Usage: size_search.py scan | score [first [count]]
"""
import os, pickle, sys
from math import exp, lgamma, log, log2
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, 'size_search_scan.pkl')
QS = (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24)
# count (two tracked) minus lighter bound with block ages, by signatures; widths near 1693 and
# widths just above a power of two (results/golf_treetop_light_*.txt)
OFFSET_WIDE = {1: 0.0, 2: 0.0, 3: 0.23, 4: 0.58, 6: 1.19, 8: 1.71, 12: 2.53, 16: 3.19, 20: 3.75, 24: 4.27}
OFFSET_NEAR = {1: 0.0, 2: 0.24, 3: 0.55, 4: 0.77, 6: 1.15, 8: 1.46, 12: 1.94, 16: 2.33, 20: 2.68, 24: 2.99}
WIDTHS = (1019, 1061, 1187, 1291, 1427, 1549, 1693, 1787, 1907, 2029, 2053, 2083, 2203)
LOAD = 5.56


# count with two tracked minus the best estimate of the truth (the three-tracked count, which
# sampling on shortened rings matches to about 0.1 bit)
OFFSET_TRUTH = {1: 0.0, 2: 0.0, 3: 0.19, 4: 0.34, 6: 0.57, 8: 0.75, 12: 1.02, 16: 1.22, 20: 1.38, 24: 1.52}
MODE = os.environ.get('MODE', 'truth')                   # 'truth' or 'bound'


def offset(m, q, mode=None):
    import numpy as np
    mode = mode or MODE
    tab = OFFSET_TRUTH if mode == 'truth' else (OFFSET_NEAR if m / 2**(m.bit_length() - 1) < 1.12 else OFFSET_WIDE)
    ks = sorted(tab)
    return float(np.interp(q, ks, [tab[x] for x in ks]))


def avg(curve, load=LOAD):
    import numpy as np
    qs = np.arange(1, 25)
    lc = np.interp(qs, sorted(curve), [curve[q] for q in sorted(curve)])
    return -log2(sum(exp(-load + q * log(load) - lgamma(q + 1)) * 2.0**-b for q, b in zip(qs, lc)))


def _scan(code):
    import treetop
    from ring_exact import RingExact
    c, g, E = code
    X = RingExact(3, c, g, E, nmax=2, shared=True)
    out = []
    for m in WIDTHS:
        k = m.bit_length() - 1
        for i0 in (4, 5, 6):
            for D in range(30, 46):
                if ((k - i0) + D + 1) % g:
                    continue
                vals, build, ver = treetop.costs(m, k, i0, D, c, g, E)
                if not (47 <= vals <= 52) or build > 620_000 or ver > 520:
                    continue
                curve = {q: -log2(treetop.coverage(X, q, m, k, i0, D)) for q in QS}       # raw count
                a = avg({q: b - offset(m, q, 'truth') for q, b in curve.items()})
                if a >= 109.5:
                    out.append(dict(vals=vals, build=build, verify=ver, avg=a, m=m, k=k, i0=i0, D=D, c=c, g=g, E=E, curve=curve))
    return out


def scan(procs=4):
    from multiprocessing import get_context
    codes = [(c, g, E) for c in range(4, 9) for g in (4, 5, 6) for E in range(max(2, g * c // 4), min(16, g * c * 5 // 8) + 1)]
    with get_context('fork').Pool(procs) as pool:
        parts = pool.map(_scan, codes)
    recs = [r for p in parts for r in p]
    keep = []
    for r in recs:                                        # stage B: undominated
        if not any(o is not r and o['vals'] <= r['vals'] and o['build'] <= r['build'] and o['verify'] <= r['verify']
                   and o['avg'] >= r['avg'] and (o['vals'], o['build'], o['verify'], -o['avg']) != (r['vals'], r['build'], r['verify'], -r['avg'])
                   for o in recs):
            keep.append(r)
    keep.sort(key=lambda r: (r['vals'], -r['avg']))
    pickle.dump(keep, open(CACHE, 'wb'))
    print(f'{len(recs)} candidates, {len(keep)} undominated', flush=True)
    return keep


GATES = tuple(int(93_300 * 2**(i / 6)) for i in range(10))          # 1/93,300 .. 1/264,000


def score(first=0, count=None):
    import numpy as np
    from size_model import fast_optimize, ring_fts
    keep = pickle.load(open(CACHE, 'rb'))
    rows = []
    for r in keep[first:(first + count) if count else None]:
        ks = sorted(r['curve'])
        cv = {q: float(np.interp(q, ks, [r['curve'][x] for x in ks])) - offset(r['m'], q) for q in range(1, 25)}
        f = ring_fts('x', r['i0'], r['k'] - r['i0'] + r['D'] + 1, r['build'], r['verify'], cv, cv[24] - 12)
        o = fast_optimize(f, gates=GATES, salts=(96, 100, 104))
        tag = (f"{r['vals']} values  m={r['m']} plain {r['i0']} ring layers {r['D']} c={r['c']} g={r['g']} E={r['E']}  "
               f"build {r['build']:,} verify {r['verify']} est. {avg(cv):.2f}")
        if o:
            res, layers, hi, salt, gate = o
            rows.append((res['bits'], f"{res['bits']:9.1f} bits = {res['size']} B  {tag}  | gate 1/{gate:,} radix {hi} salt {salt} "
                                      f"coverage {res['coverage_units']:.3f} chains {tuple(l[0] for l in layers)}"))
    rows.sort()
    print(f'MODE={MODE}: {len(rows)} feasible of {len(keep)}; the leader is 22479.7 bits = 2810 B')
    for _, line in rows[:40]:
        print(line)


if __name__ == '__main__':
    if sys.argv[1] == 'scan':
        scan()
    else:
        score(*(int(x) for x in sys.argv[2:]))
