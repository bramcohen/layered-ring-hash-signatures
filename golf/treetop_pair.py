#!/usr/bin/env python3
"""Second moment of the tree-top ring's coverage, by exact sampling on shortened rings.

The competition's security argument needs E[cov^2] over the signatures at one position, i.e.
the chance that two independent fresh targets are both covered, not only the mean.  This
prints rho(q) = E[N^2] / E[N]^2, N the number of covered targets, for the 50-value set's
width and depth code on rings shortened to 2 and 3 blocks, to see how rho grows per block.
"""
import os, sys, random, time
from math import log2
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import treetop_check as T
M, K, I0, C, G, E = 1693, 10, 5, 7, 5, 14


def run(args):
    params, q, n, seed = args
    R, top = T.make(*params)
    rng = random.Random(seed)
    s = s2 = big = 0
    for _ in range(n):
        x = R.covered([T.sample(R, top, rng) for _ in range(q)])
        s += x; s2 += x * x; big = max(big, x)
    return s, s2, big


if __name__ == '__main__':
    procs = 4
    for D, cases in ((4, ((2, 400000), (4, 400000), (8, 400000), (16, 300000))),
                     (9, ((2, 1200000), (4, 1200000), (8, 1200000), (16, 800000)))):
        params = (M, K, I0, D, C, G, E)
        R, top = T.make(*params)
        total = 2.0**I0 * 2.0**R.D * float(R.N)**R.ng
        print(f'{D} ring layers ({R.ng} blocks), {log2(total):.1f} bits of targets', flush=True)
        for q, n in cases:
            t = time.time()
            with T.Pool(procs) as pool:
                parts = pool.map(run, [(params, q, n // procs, 7000 * q + i) for i in range(procs)])
            k = n // procs
            rhos = [(s2 / k) / (s / k)**2 for s, s2, _ in parts]
            s = sum(p[0] for p in parts); s2 = sum(p[1] for p in parts)
            nn = k * procs
            print(f'   q={q:3d}  mean N {s / nn:10.2f}  rho {(s2 / nn) / (s / nn)**2:9.1f} = 2^{log2((s2 / nn) / (s / nn)**2):.2f}'
                  f'  (quarters 2^{log2(min(rhos)):.2f}..2^{log2(max(rhos)):.2f})  largest N {max(p[2] for p in parts)}'
                  f'   ({time.time() - t:.0f}s)', flush=True)
