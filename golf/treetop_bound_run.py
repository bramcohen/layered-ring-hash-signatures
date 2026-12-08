#!/usr/bin/env python3
"""Tree-top bound at full size for one parameter set, by q, and its average at the leader's load.
Usage: treetop_bound_run.py m k i0 D c g E K [qmax]"""
import sys, os, time
from math import log2, exp, log, lgamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import ring_bound as RB, treetop_bound as TB
m, k, i0, D, c, g, E, K = (int(x) for x in sys.argv[1:9])
qmax = int(sys.argv[9]) if len(sys.argv) > 9 else 24
lam = (2**40 + 2**32 + 2**21) / 209_076_912_225
tab = RB.table(c, g, E, K)
tot = 0.0
print(f'm={m} tree depth {k} plain {i0} ring layers {D} c={c} g={g} E={E}, {K} tracked', flush=True)
for q in range(int(os.environ.get('QMIN', '1')), qmax + 1):
    t = time.time()
    v = TB.coverage_bound(m, k, i0, D, c, g, E, q, K=K, tab=tab, prune=float(os.environ.get('PRUNE', '0')), simple=bool(os.environ.get('SIMPLE')))
    pq = exp(-lam + q * log(lam) - lgamma(q + 1))
    tot += pq * v
    print(f'   q={q:3d}  bound {-log2(v):7.2f}   running average {-log2(tot):7.2f}   ({time.time() - t:.0f}s)', flush=True)
tail = sum(exp(-lam + q * log(lam) - lgamma(q + 1)) for q in range(qmax + 1, 200))
print(f'average over q <= {qmax}: {-log2(tot):.2f} bits; keys with more signatures have probability 2^{log2(tail):.1f} and are not included')
