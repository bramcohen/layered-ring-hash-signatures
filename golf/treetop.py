#!/usr/bin/env python3
"""Ring with a tree top: every route enters at node 0.

With halving offsets and a common start node, the nodes reachable after i layers are the
2^i subset sums of the first i offsets, all different while 2^i <= m.  So the first
k = floor(log2 m) layers are a binary tree, and only below that does the structure behave as
a ring of width m.  This replaces the separate Merkle tree over layer 0.

  * plain layers 0 .. i0-1: the sibling is revealed in full (chain length 1).  With many
    signatures per key these siblings are nearly always known anyway.
  * tree layers i0 .. k-1: siblings carry chains and take part in the fixed-sum blocks, as
    ring layers do.  In a tree nothing outside the route can supply a sibling: only signatures
    still on the route matter, and that part of the count is exact.
  * ring layers k .. : as before (approximate count, off-route signatures taken as uniform).

Signature values: k + D + 1 as before (k siblings above the ring, D ring layers, the bottom
secret), but k - i0 of the top siblings now carry depth information.

A target is covered only if some earlier signature shares its first i0 branch bits; the number
that do is Binomial(q, 2^-i0), which replaces the "starts at the same node" factor.
"""
import os, sys
from math import comb, log2, lgamma, log, exp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from ring_exact import RingExact


def coverage(X, q, m, k, i0, D):
    """C(q) for tree layers i0..k-1 followed by D ring layers and the bottom secret.
    X: RingExact (or RingExactW) for the depth code; its width argument is not used."""
    g, nmax = X.g, X.nmax
    coords = (k - i0) + D + 1
    assert coords % g == 0 and 0 <= i0 <= k
    ng = coords // g
    # companions at layer i0: earlier signatures with the target's first i0 branch bits
    p = 2.0 ** -i0
    v = np.zeros(nmax + 1)
    for n in range(1, q + 1):
        v[min(n, nmax)] += comb(q, n) * p**n * (1 - p)**(q - n)
    ring_w = X._weights(q, m)
    zero = np.zeros(X.S)
    one = np.ones(X.S)
    tree_w = ([zero, zero], [[one if (j == 0 and pd == 0) else zero for pd in range(X.npd)] for j in (0, 1)])
    layer = i0
    for b in range(ng):
        V = np.zeros((nmax + 1, X.S))
        for n in range(nmax + 1):
            V[n, X.start[n]] = v[n]
        V = V.sum(axis=0, keepdims=True)
        for u in range(g):
            if b == ng - 1 and u == g - 1:
                return float((V @ X.Bot)[0])
            w1, w0 = tree_w if layer < k else ring_w
            nxt = np.zeros_like(V)
            for j in (0, 1):
                nxt += (X.A1[u][j].T @ (V * w1[j]).T).T
                for pd in range(X.npd):
                    nxt += (X.A0[u][j][pd].T @ (V * w0[j][pd]).T).T
            V = nxt
            layer += 1
        v = V[0, X.start]


QG = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 32, 40, 48, 64]


def avg_bits(X, m, k, i0, D, lam, qmax=64):
    qg = [q for q in QG if q <= qmax]
    col = [coverage(X, q, m, k, i0, D) for q in qg]
    qs = np.arange(1, qmax + 1)
    lc = np.interp(qs, qg, np.log2(col))
    pm = np.array([exp(-lam + q * log(lam) - lgamma(q + 1)) for q in qs])
    return -log2(float((pm * 2.0**lc).sum()))


def costs(m, k, i0, D, c, g, E):
    """(values, signing compressions, verification compressions), one compression per call.
    Layers 0..k are the tree (2^i nodes at layer i), layers k+1..k+D the ring (m nodes each),
    the last of them the bottom."""
    coords = (k - i0) + D + 1
    values = k + D + 1
    build = m * (c + 2)                                        # bottom: PRF, chain, final hash
    build += (D - 1) * m * (c + 1)                             # ring layers above it: chain and hash
    build += sum(2**i for i in range(i0 + 1, k + 1)) * (c + 1) # tree nodes under a digit layer
    build += sum(2**i for i in range(1, i0 + 1)) * 2 + 1       # plain tree nodes, and the root
    verify = 2 + (coords // g) * E + (k - i0 + D) * (c + 1) + 2 * i0 + 1
    return values, build, verify


def search(lam, sign_max, verify_at_51, need, margin, procs=4):
    """Fewest values for a tree-top ring within the budgets.  The verification allowance moves
    with the size: 0.8203 compressions per byte, 16 bytes per value."""
    from multiprocessing import get_context
    codes = [(c, g, E) for c in range(4, 9) for g in (4, 5, 6)
             for E in range(max(2, g * c // 4), min(16, g * c * 5 // 8) + 1)]
    with get_context('fork').Pool(procs) as pool:
        parts = pool.map(_scan, [(code, lam, sign_max, verify_at_51, need + margin) for code in codes])
    return sorted(x for part in parts for x in part)


def _widths():
    from math import sqrt
    def order2(p):
        x, n = 2, 1
        while x != 1:
            x = x * 2 % p; n += 1
        return n
    def good(n):
        p = n - 1
        while True:
            if p % 2 and all(p % d for d in range(3, int(sqrt(p)) + 1, 2)) and order2(p) == p - 1:
                return p
            p -= 1
    if os.environ.get('WIDTHS'):
        return sorted(int(x) for x in os.environ['WIDTHS'].split(','))
    return sorted({good(int(2**(k / 4)) + 1) for k in range(36, 50)})    # 512 .. 4871


def _scan(args):
    (c, g, E), lam, sign_max, verify_at_51, need = args
    X = RingExact(3, c, g, E, nmax=2, shared=True)
    out = []
    for m in _widths():
        k = m.bit_length() - 1
        for i0 in [int(x) for x in os.environ.get('PLAIN', '5,6,7').split(',')]:
            if i0 >= k:
                continue
            for D in range(20, 46):
                if ((k - i0) + D + 1) % g:
                    continue
                vals, build, ver = costs(m, k, i0, D, c, g, E)
                if build > sign_max or ver > verify_at_51 - 0.8203 * 16 * (51 - vals) or vals > 53:
                    continue
                b = avg_bits(X, m, k, i0, D, lam, qmax=48)
                if b >= need:
                    out.append((vals, -round(b, 2), build, ver, m, k, i0, D, c, g, E))
    return out


if __name__ == '__main__':
    lam = (2**40 + 2**32 + 2**21) / 209_076_912_225
    print(f'mean load {lam:.2f}; the leader has 51 values, sign 573,214, verify 525, 112.9 bits (certified)')
    print('tree-top ring, count with two tracked signatures plus one bit of margin (the count ran '
          '0.1 to 0.6 bits optimistic against sampling on small tree-top instances)')
    lam = float(os.environ.get('LAM', lam))
    res = search(lam, int(os.environ.get('SIGN', 573_214)), int(os.environ.get('VERIFY', 525)),
                 float(os.environ.get('NEED', 112.904)), float(os.environ.get('MARGIN', '1.0')))
    seen = set()
    for r in res:
        if r[0] in seen and len([x for x in seen]) > 0 and sum(1 for x in res[:res.index(r)] if x[0] == r[0]) >= 3:
            continue
        seen.add(r[0])
        vals, nb, build, ver, m, k, i0, D, c, g, E = r
        print(f'   {vals} values  {-nb:.2f} bits  sign {build:,}  verify {ver}  m={m} tree depth {k} plain {i0} '
              f'ring layers {D} c={c} g={g} E={E}   projected size about {2824 - 16 * (51 - vals)} bytes')
