#!/usr/bin/env python3
"""Sampled coverage of the power-of-two (De Bruijn) tree-top ring.
Usage: debruijn_sample.py k i0 D c g E  q:n [q:n ...]"""
import os, sys, random, time
from math import log2, sqrt
import multiprocessing
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from debruijn import DeBruijn
import treetop
from ring_exact import RingExact
Pool = multiprocessing.get_context('fork').Pool


def run(args):
    params, q, n, seed = args
    R = DeBruijn(*params); rng = random.Random(seed)
    return sum(R.covered([R.sample(rng) for _ in range(q)]) for _ in range(n))


if __name__ == '__main__':
    params = tuple(int(x) for x in sys.argv[1:7])
    k, i0, D, c, g, E = params
    R = DeBruijn(*params)
    X = RingExact(3, c, g, E, nmax=2, shared=True)
    print(f'De Bruijn ring: width {R.m}, plain {i0}, ring layers {D}, c={c} g={g} E={E} ({R.ng} blocks)', flush=True)
    for item in sys.argv[7:]:
        q, n = (int(x) for x in item.split(':'))
        chunks, t = 24, time.time()
        with Pool(6) as pool:
            parts = pool.map(run, [(params, q, n // chunks, 31000 * q + i) for i in range(chunks)])
        vals = [p / (n // chunks) / R.total for p in parts]
        mean = sum(vals) / chunks
        se = sqrt(sum((v - mean)**2 for v in vals) / (chunks - 1) / chunks)
        cnt = treetop.coverage(X, q, R.m, k, i0, D)
        print(f'   q={q}: sampled {-log2(mean):.3f} (+-{log2(1 + se / mean):.3f})   count for a ring of this width, two tracked {-log2(cnt):.3f}'
              f'   sampled/count probability {mean / cnt:.2f}   ({time.time() - t:.0f}s)', flush=True)
