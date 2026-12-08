#!/usr/bin/env python3
"""Check golf/treetop.py against exact sampling on small instances.

A target is covered above layer i0 exactly when some signature shares its node at layer i0,
so the structure from layer i0 down can be handed to ring.Ring as it is: offsets
X_i0, X_i0+1, ..., start node = the node reached after i0 random branch bits from node 0, and
no top tree.  Ring.covered then counts covered targets exactly.
"""
import os, sys, random, time
from math import log2
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import multiprocessing
from ring import Ring
from ring_exact import RingExact
import treetop

Pool = multiprocessing.get_context('fork').Pool


def _restricted_covered():
    """Ring.covered with the final count limited to targets that start at a node in
    self.allowed.  Ring.covered counts a covered suffix from every node of its first layer;
    here that layer is layer i0 of a tree, where only 2^i0 of the m positions are nodes.
    Without the restriction, suffixes from positions that are not nodes are counted (one
    signature's sibling and another's path can make such a position look computable)."""
    import inspect, textwrap
    src = textwrap.dedent(inspect.getsource(Ring.covered))
    tail = src[src.index('    # top tree: which start nodes'):]
    src = src.replace(tail, '    return sum(a[0] for j, a in cur.items() if j in self.allowed)\n')
    src = src.replace('def covered(', 'def covered_real(')
    ns = {}
    exec(src, vars(sys.modules[Ring.__module__]), ns)
    return ns['covered_real']


def make(m, k, i0, D, c, g, E):
    half = (m + 1) // 2
    X = [pow(half, i, m) for i in range(k + D)]
    R = Ring(m, (k - i0) + D, c, g, E, X[i0:], True)
    R.k, R.pad = 0, set()                       # no top tree
    nodes = {0}
    for x in X[:i0]:
        nodes |= {(j + x) % m for j in nodes}
    R.allowed = nodes                           # the real nodes of layer i0
    R.covered_all = R.covered                   # the unrestricted count, kept for comparison
    R.covered = _restricted_covered().__get__(R)
    return R, X[:i0]


def sample(R, top, rng):
    m = R.m
    j = 0
    for x in top:
        if rng.getrandbits(1):
            j = (j + x) % m
    path, bits = [j], []
    for i in range(R.D):
        b = rng.getrandbits(1)
        bits.append(b)
        j = (j + b * R.X[i]) % m
        path.append(j)
    dep = []
    for _ in range(R.ng):
        dep.extend(R._codeword(rng))
    return path, bits, dep


def run(args):
    params, q, n, seed = args
    R, top = make(*params)
    rng = random.Random(seed)
    return sum(R.covered([sample(R, top, rng) for _ in range(q)]) for _ in range(n))


if __name__ == '__main__':
    procs = 6
    for params, cases in (((509, 8, 3, 6, 4, 6, 6), ((4, 300000), (8, 300000), (24, 120000))),
                          ((509, 8, 5, 8, 4, 6, 6), ((4, 300000), (8, 300000), (24, 120000))),
                          ((1019, 9, 3, 8, 6, 5, 12), ((4, 300000), (8, 300000), (16, 200000))),
                          ((1019, 9, 5, 5, 6, 5, 12), ((4, 300000), (8, 300000), (16, 200000))),
                          ((1019, 9, 6, 6, 6, 5, 12), ((8, 300000), (16, 200000)))):
        m, k, i0, D, c, g, E = params
        R, top = make(*params)
        total = 2.0**i0 * 2.0**R.D * float(R.N)**R.ng
        Xs = {n: RingExact(m, c, g, E, nmax=n, shared=True) for n in (2, 3, 4)}
        print(f'm={m} tree depth {k}, plain {i0}, ring layers {D}, c={c} g={g} E={E}', flush=True)
        for q, n in cases:
            t = time.time()
            with Pool(procs) as pool:
                parts = pool.map(run, [(params, q, n // procs, 1000 * q + i) for i in range(procs)])
            samp = -log2(sum(parts) / (n // procs * procs) / total)
            lo, hi = (-log2(max(parts) / (n // procs) / total), -log2(min(parts) / (n // procs) / total))
            cnt = {nm: -log2(treetop.coverage(Xs[nm], q, m, k, i0, D)) for nm in Xs}
            print(f'   q={q:3d}  sampled {samp:.2f} (parts {lo:.2f}..{hi:.2f})   count, 2 tracked {cnt[2]:.2f}   3 tracked {cnt[3]:.2f}   4 tracked {cnt[4]:.2f}'
                  f'   ({time.time() - t:.0f}s)', flush=True)
