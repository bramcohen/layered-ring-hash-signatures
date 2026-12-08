#!/usr/bin/env python3
"""Checks on the 50-value tree-top set of results/golf_treetop.txt
(m=1693, tree depth 10, 5 plain layers, 39 ring layers, c=7 g=5 E=14).

  count:   the full-size average with two and three tracked signatures, and the count on
           shortened rings with the same depth code;
  sample:  exact sampling (as treetop_check.py) on the same shortened rings.

Usage: treetop_check50.py count | sample
"""
import os, sys, time
from math import log2
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
M, K, I0, C, G, E = 1693, 10, 5, 7, 5, 14
LAM = (2**40 + 2**32 + 2**21) / 209_076_912_225
SHORT = ((4, ((2, 400000), (4, 400000), (8, 400000), (12, 300000), (16, 300000), (24, 200000))),
         (9, ((4, 1200000), (8, 1200000), (16, 800000), (24, 600000))))

if sys.argv[1] == 'count':
    import treetop
    from ring_exact import RingExact
    for n in (2, 3):
        t = time.time()
        X = RingExact(M, C, G, E, nmax=n, shared=True)
        print(f'{n} tracked: {X.S} states, built in {time.time() - t:.0f}s', flush=True)
        print(f'   full size (39 ring layers), average at mean load {LAM:.2f}: '
              f'{treetop.avg_bits(X, M, K, I0, 39, LAM, qmax=48):.2f} bits', flush=True)
        print('   by q: ' + '  '.join(f'{q}: {-log2(treetop.coverage(X, q, M, K, I0, 39)):.2f}'
                                      for q in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32)), flush=True)
        for D, cases in SHORT:
            print(f'   {D} ring layers: ' + '  '.join(
                f'{q}: {-log2(treetop.coverage(X, q, M, K, I0, D)):.2f}' for q, _ in cases), flush=True)
        del X
else:
    import treetop_check as T
    procs = 4
    for D, cases in SHORT:
        params = (M, K, I0, D, C, G, E)
        R, top = T.make(*params)
        total = 2.0**I0 * 2.0**R.D * float(R.N)**R.ng
        print(f'{D} ring layers ({R.ng} blocks)', flush=True)
        for q, n in cases:
            t = time.time()
            with T.Pool(procs) as pool:
                parts = pool.map(T.run, [(params, q, n // procs, 5000 * q + i) for i in range(procs)])
            samp = -log2(sum(parts) / (n // procs * procs) / total)
            lo, hi = (-log2(max(parts) / (n // procs) / total), -log2(min(parts) / (n // procs) / total))
            print(f'   q={q:3d}  sampled {samp:.2f} (quarters {lo:.2f}..{hi:.2f})   ({time.time() - t:.0f}s)', flush=True)
