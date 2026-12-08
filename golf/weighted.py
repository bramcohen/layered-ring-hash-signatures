#!/usr/bin/env python3
"""Weighted depth patterns for the ring.

The leaders draw the fixed-sum codewords of their few-time signature with non-uniform weights
chosen to lower coverage.  Here the same idea is tried on the ring, restricted to weights of
product form: a pattern (e_1, ..., e_g) with sum E has weight phi(e_1) * ... * phi(e_g).  That
family keeps the layer-by-layer count valid as it stands, because the law of the next depth
given the partial sum is still a function of the partial sum.  (Multiplying phi(e) by t^e
changes nothing under a fixed sum, so phi has c - 1 real degrees of freedom.)

RingExactW is ring_exact.RingExact with that law for the target and for every signature.
"""
import os, sys
from math import log2, lgamma, log, exp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from ring_exact import RingExact


class RingExactW(RingExact):
    def __init__(self, m, c, g, E, phi, nmax=2, shared=True):
        self.m, self.c, self.g, self.E, self.nmax, self.shared = m, c, g, E, nmax, shared
        self.phi = phi = [float(x) for x in phi]
        assert len(phi) == c + 1 and min(phi) >= 0
        cnt = [[0.0] * (E + 1) for _ in range(g + 1)]
        cnt[0][0] = 1.0
        for r in range(1, g + 1):
            for s in range(E + 1):
                cnt[r][s] = sum(phi[e] * cnt[r - 1][s - e] for e in range(min(c, s) + 1))
        self.cnt, self.N = cnt, cnt[g][E]          # N is now the total weight
        self.states, self.index = [], {}

        def gen(n, lo, cur):
            if len(cur) == n:
                yield tuple(cur)
                return
            for s in range(lo, E + 1):
                yield from gen(n, s, cur + [s])
        for n in range(nmax + 1):
            for sums in gen(n, 0, []):
                for st in range(E + 1):
                    self.index[(st, sums)] = len(self.states)
                    self.states.append((st, sums))
        self.S = len(self.states)
        self.n_of = np.array([len(s[1]) for s in self.states])
        self.start = [self.index[(0, (0,) * n)] for n in range(nmax + 1)]
        self._build()
        # law of one coordinate
        pm = [phi[d] * cnt[g - 1][E - d] / self.N if d <= E else 0.0 for d in range(c + 1)]
        self.Fd = np.cumsum(pm)

    def _draw(self, r, s):
        tot = self.cnt[r][self.E - s]
        if tot == 0:
            return []
        return [(d, self.phi[d] * self.cnt[r - 1][self.E - s - d] / tot)
                for d in range(min(self.c, self.E - s) + 1) if self.phi[d] * self.cnt[r - 1][self.E - s - d] > 0]

    def pattern_bits(self):
        """(entropy, collision entropy) of one block's pattern, in bits."""
        import itertools
        ps = []
        for w in itertools.product(range(self.c + 1), repeat=self.g):
            if sum(w) == self.E:
                p = 1.0
                for e in w:
                    p *= self.phi[e]
                if p:
                    ps.append(p / self.N)
        ps = np.array(ps)
        return float(-(ps * np.log2(ps)).sum()), float(-log2((ps**2).sum()))


QG = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 32, 40, 48, 64]


def avg_bits(X, m, D, lam, qmax=64):
    ng = (D + 1) // X.g
    col = [X.coverage(q, {ng}, m)[ng] for q in QG if q <= qmax]
    qs = np.arange(1, qmax + 1)
    lc = np.interp(qs, [q for q in QG if q <= qmax], np.log2(col))
    pm = np.array([exp(-lam + q * log(lam) - lgamma(q + 1)) for q in qs])
    return -log2(float((pm * 2.0**lc).sum()))


if __name__ == '__main__':
    # uniform weights must reproduce RingExact
    m, D, c, g, E, lam = 1019, 44, 6, 5, 12, 8.0
    a = avg_bits(RingExact(m, c, g, E, nmax=2, shared=True), m, D, lam)
    b = avg_bits(RingExactW(m, c, g, E, [1.0] * (c + 1)), m, D, lam)
    print(f'uniform check: RingExact {a:.4f}  RingExactW {b:.4f}')
