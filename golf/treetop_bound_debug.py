#!/usr/bin/env python3
"""Bound against heavy exact sampling on small tree-top instances, to locate under-counting.
Usage: treetop_bound_debug.py m k i0 D c g E  q:n [q:n ...]"""
import sys, os, time
from math import log2, sqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import treetop_check as T, treetop, treetop_bound as TB, ring_bound as RB
from ring_exact import RingExact
m, k, i0, D, c, g, E = (int(x) for x in sys.argv[1:8])
params = (m, k, i0, D, c, g, E)
R, top = T.make(*params)
total = 2.0**i0 * 2.0**R.D * float(R.N)**R.ng
tab = RB.table(c, g, E, 3)
X = RingExact(m, c, g, E, nmax=3, shared=True)
print(f'm={m} tree depth {k} plain {i0} ring layers {D} c={c} g={g} E={E}', flush=True)
for item in sys.argv[8:]:
    q, n = (int(x) for x in item.split(':'))
    chunks, t = 24, time.time()
    with T.Pool(6) as pool:
        parts = pool.map(T.run, [(params, q, n // chunks, 77000 * q + i) for i in range(chunks)])
    vals = [p / (n // chunks) / total for p in parts]
    mean = sum(vals) / chunks
    se = sqrt(sum((v - mean)**2 for v in vals) / (chunks - 1) / chunks)
    b = TB.coverage_bound(m, k, i0, D, c, g, E, q, K=3, tab=tab, simple=True)
    cnt = treetop.coverage(X, q, m, k, i0, D)
    print(f'   q={q}: sampled {-log2(mean):.3f} (+-{log2(1 + se / mean):.3f})   bound {-log2(b):.3f}   count {-log2(cnt):.3f}'
          f'   bound/sampled probability {b / mean:.3f}   ({time.time() - t:.0f}s)', flush=True)
