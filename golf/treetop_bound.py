#!/usr/bin/env python3
"""Provable-style upper bound on the coverage of the tree-top ring (see treetop.py).

Built on ring_bound.py (BOUND.md); what changes for a tree top:

  plain layers 0 .. i0-1   A target is covered only if a signature shares its first i0 branch
                           bits: the sibling at a plain layer is disclosed only by a signature
                           through the same node going the same way, and if it is computed
                           from below instead, nobody is on the route at the next layer.
                           The number that do is Binomial(q, 2^-i0), used exactly.
  tree layers i0 .. k-1    one or more whole blocks.  No node here has a second reachable
                           parent, so only signatures on the route can disclose a sibling.
                           Tracked exactly, with one relaxation: when two or more signatures
                           leave the route at a layer, that layer is taken as covered (the
                           sibling can only be computed from below by signatures that left
                           there, and that needs at least two).  More than K on the route:
                           depths waived for the block, as in the ring.
  ring layers              ring_bound.py, with two changes.
      * Nobody is uniform over the ring.  A signature that has not acted is at a given node
        of layer i with chance at most ceil(2^i / m) / 2^i, because its 2^i branch patterns
        put it at distinct integer positions (the same fact as Lemma R).  Conditioning on it
        not being among the signatures that share the target's first i0 bits costs a factor
        1 / (1 - 2^-i0).  Its weight in units of 1/m is the product, the largest over the
        layers of each level of each block.
      * Signatures that left the route in a tree block are returners of unknown finishing
        coordinate, aged from that block.

Not a certificate: the same steps are unproved as in BOUND.md, plus the ones above.
"""
import os, sys
from math import ceil, comb, log2, lgamma, log, exp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
import ring_bound as RB


def tree_block(tab, n0):
    """One block of tree layers starting with n0 signatures on the route.
    Returns {(n1, left): chance the block is covered and n1 are on the route after it}."""
    K, Nc, g, c, X = tab.K, tab.Nc, tab.g, tab.c, tab.X
    out = {}
    if n0 > K:                                           # depths waived
        W = np.zeros(n0 + 1); W[n0] = 1.0
        for u in range(g):
            W2 = np.zeros(n0 + 1)
            for n in range(1, n0 + 1):
                if W[n]:
                    for k in range(n + 1):
                        W2[k] += W[n] * comb(n, k) / 2.0**n
            W = W2
        for n1 in range(n0 + 1):
            if W[n1]:
                out[(n1, n0 - n1)] = float(W[n1])
        return out
    T = np.zeros(tab.S); T[X.start[n0]] = 1.0
    for u in range(g):
        nT = np.zeros(tab.S)
        for l in range(K + 1):
            nT += T @ tab.B0[u][l]                       # a signature on the route covers it
            if l >= 2:                                   # two or more leave: taken as covered
                for e in range(c + 1):
                    nT += T @ tab.Bn[u][e][l]
        T = nT
    for n1 in range(n0 + 1):
        v = float(T[X.start[n1]])
        if v:
            out[(n1, n0 - n1)] = v
    return out


def fresh_weight(m, i, i0):
    return m * ceil(2**i / m) / 2**i / (1 - 2.0**-i0)


def coverage_bound(m, k, i0, D, c, g, E, q, K=3, tab=None, **kw):
    """Upper bound on C(q): tree layers i0..k-1, then D ring layers and the bottom secret."""
    tab = tab or RB.table(c, g, E, K)
    assert (k - i0) % g == 0 and (D + 1) % g == 0 and 2**k < m
    tb = (k - i0) // g
    P = max(1, ceil((RB.first_return_plain(m) - (g - 1)) / g)) + 1
    p0 = 2.0**-i0
    lost = 0.0
    pop = {}                                             # (n on route, [left in tree block j])
    for n0 in range(1, q + 1):
        pop[(n0, ())] = comb(q, n0) * p0**n0 * (1 - p0)**(q - n0)
    for j in range(tb):
        nxt = {}
        for (n, hist), w in pop.items():
            for (n1, left), v in tree_block(tab, n).items():
                key = (n1, hist + (left,))
                nxt[key] = nxt.get(key, 0.0) + w * v
        pop = nxt
    init = {}
    for (n, hist), w in pop.items():
        if n > tab.Nc:                                   # more on the route than the tables hold
            lost += w
            continue
        # hist[-1] left in the last tree block: age 1 at the first ring block
        pipe = [(0, 0, 0, 0)] * P
        old = A = 0
        for age, left in enumerate(reversed(hist), start=1):
            if age <= P:
                pipe[age - 1] = (0, 0, 0, left)
            elif age == P + 1:
                old += left
            else:
                A += left
        st = (n, tuple(pipe), old, A, 0)
        init[st] = init.get(st, 0.0) + w

    def fresh(b, ustar):
        lay = [k + b * g + u for u in range(g)]
        lay = [i for i in lay if i < k + D] or [k + D - 1]          # the bottom coordinate has no outside events
        early = [fresh_weight(m, i, i0) for u, i in enumerate(lay) if u < ustar]
        late = [fresh_weight(m, i, i0) for u, i in enumerate(lay) if u >= ustar]
        return [max(early) if early else 1.0, max(late) if late else 1.0]
    return RB.coverage_bound(m, D, c, g, E, q, K=K, tab=tab, use_top=False, init=(init, lost), fresh=fresh, **kw)


if __name__ == '__main__':
    import time
    M, K_, I0, C, G, E = 1693, 10, 5, 7, 5, 14
    Kt = int(os.environ.get('KT', '2'))
    tab = RB.table(C, G, E, Kt)
    sampled = {4: {2: 30.57, 4: 27.75, 8: 24.89, 12: 23.13, 16: 21.84, 24: 19.97},
               9: {4: 40.98, 8: 37.76, 16: 34.00, 24: 31.64}}
    for D in [int(x) for x in os.environ.get('DS', '4,9').split(',')]:
        qs = sorted(sampled.get(D, {})) or [int(x) for x in os.environ.get('QS', '1,2,4,8').split(',')]
        for q in qs:
            t = time.time()
            b = -log2(coverage_bound(M, K_, I0, D, C, G, E, q, K=Kt, tab=tab, simple=bool(os.environ.get('SIMPLE'))))
            s = sampled.get(D, {}).get(q)
            print(f'{D} ring layers  q={q:3d}  bound {b:7.2f}' + (f'   sampled {s:.2f}   bound - sampled {b - s:+.2f}' if s else '')
                  + f'   ({time.time() - t:.0f}s, {Kt} tracked)', flush=True)
