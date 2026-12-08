#!/usr/bin/env python3
"""The ring with a power-of-two width: the binary De Bruijn graph with a tree top.

Every route starts at node 0.  The step is  node -> (2 * node + bit) mod 2^k,  so a node is the
last k branch bits, the first k layers are a binary tree, and from layer k on every layer has
2^k nodes.  One chain per node, as in the paper's shared-chain ring.  T = k + D steps, then the
bottom secret.  Layers 0 .. i0-1 are plain (chain length 1: the sibling is given in full);
layers i0 .. T-1 and the bottom carry depth digits in fixed-sum blocks of g.

Two nodes that differ only in their oldest bit ("buddies") have the SAME two children.  In the
prime-width ring neighbouring nodes share one child.  So here a single signature through the
buddy of a node makes that node's value computable (it passes through one child and discloses
the other's chain), which the prime ring needs two signatures for.

covered(sigs): exact number of targets that can be signed from what the signatures disclosed,
in the forward-computation model, by the same closure and suffix count as ring.Ring.covered.
"""
import os, sys, random
from math import log2
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from ring import Ring


class DeBruijn:
    def __init__(self, k, i0, D, c, g, E):
        self.k, self.i0, self.D, self.c, self.g, self.E = k, i0, D, c, g, E
        self.m = 1 << k
        self.T = k + D
        self.coords = self.T - i0 + 1
        assert self.coords % g == 0 and 0 <= i0 <= k
        self.ng = self.coords // g
        self._code = Ring(3, g - 1, c, g, E, None, True)      # only for its codeword sampler
        self.N = self._code.N
        self.total = 2.0**self.T * float(self.N)**self.ng

    def sample(self, rng):
        m = self.m
        j, path, bits = 0, [0], []
        for _ in range(self.T):
            b = rng.getrandbits(1)
            bits.append(b)
            j = (2 * j + b) % m
            path.append(j)
        dep = []
        for _ in range(self.ng):
            dep.extend(self._code._codeword(rng))
        return path, bits, dep                              # dep[x]: coordinate x = layer i0 + x

    def covered(self, sigs):
        m, k, T, i0, c, g, E = self.m, self.k, self.T, self.i0, self.c, self.g, self.E
        half = m >> 1
        edge = [dict() for _ in range(T)]                   # edge[i][child]: deepest disclosure of the child's chain
        onpath = [set() for _ in range(T + 1)]
        bottom = {}
        for path, bits, dep in sigs:
            for i in range(T):
                onpath[i].add(path[i])
                sib = (2 * path[i] + 1 - bits[i]) % m
                d = c if i < i0 else dep[i - i0]
                if edge[i].get(sib, -1) < d:
                    edge[i][sib] = d
            onpath[T].add(path[T])
            if bottom.get(path[T], -1) < dep[T - i0]:
                bottom[path[T]] = dep[T - i0]

        def parents(i, ch):                                 # nodes of layer i with child ch
            p = ch >> 1
            return (p, p | half) if i >= k else (p,)
        known = [None] * (T + 1)
        known[T] = set(onpath[T])
        for i in range(T - 1, -1, -1):
            kn, below, ed = set(onpath[i]), known[i + 1], edge[i]
            for ch in (below | ed.keys()):
                for j in parents(i, ch):
                    if j not in kn:
                        c0, c1 = (2 * j) % m, (2 * j + 1) % m
                        if (c0 in below or c0 in ed) and (c1 in below or c1 in ed):
                            kn.add(j)
            known[i] = kn
        cur = {}
        for j, a in bottom.items():
            arr = [0] * (E + 1)
            for e in range(min(a, E) + 1):
                arr[e] = 1
            cur[j] = arr
        if (T - i0) % g == 0:                               # the bottom is the first coordinate of its block
            cur = {j: [a[E]] + [0] * E for j, a in cur.items() if a[E]}
        for p in range(T - 1, -1, -1):
            ed, below, new = edge[p], known[p + 1], {}
            for ch, arr in cur.items():
                b = ch & 1
                sib = ch ^ 1
                a = c if sib in below else ed.get(sib, -1)
                if a < 0:
                    continue
                for j in parents(p, ch):
                    tgt = new.get(j)
                    if tgt is None:
                        tgt = new[j] = [0] * (E + 1)
                    if p < i0:                              # plain layer: no digit
                        for s, v in enumerate(arr):
                            tgt[s] += v
                    else:
                        for s, v in enumerate(arr):
                            if v:
                                for e in range(min(a, E - s) + 1):
                                    tgt[s + e] += v
            cur = new
            if p >= i0 and (p - i0) % g == 0:
                cur = {j: [a[E]] + [0] * E for j, a in cur.items() if a[E]}
        return cur[0][0] if 0 in cur else 0


def brute(R, sigs):
    """Independent check on tiny instances: explicit closure, then every target."""
    import itertools
    m, k, T, i0, c, g, E = R.m, R.k, R.T, R.i0, R.c, R.g, R.E
    kn = set()                                              # ('n', layer, node) raw value; ('c', layer, node, pos); ('s', node, pos)
    for path, bits, dep in sigs:
        for i in range(T):
            sib = (2 * path[i] + 1 - bits[i]) % m
            d = c if i < i0 else dep[i - i0]
            for pos in range(c - d, c + 1):
                kn.add(('c', i + 1, sib, pos))
        for pos in range(c - dep[T - i0], c + 1):
            kn.add(('s', path[T], pos))
    changed = True
    while changed:
        changed = False
        for j in range(m):
            if ('s', j, c) in kn and ('n', T, j) not in kn:
                kn.add(('n', T, j)); changed = True
        for i in range(T, 0, -1):
            for j in range(m):
                if ('n', i, j) in kn and ('c', i, j, 0) not in kn:
                    for pos in range(c + 1):
                        kn.add(('c', i, j, pos))
                    changed = True
        for i in range(T):
            for j in range(m if i >= k else 1 << i):
                if ('n', i, j) not in kn and ('c', i + 1, (2 * j) % m, c) in kn and ('c', i + 1, (2 * j + 1) % m, c) in kn:
                    kn.add(('n', i, j)); changed = True
    words = [w for w in itertools.product(range(c + 1), repeat=g) if sum(w) == E]
    count = 0
    for bits in itertools.product((0, 1), repeat=T):
        j, sibs = 0, []
        for b in bits:
            sibs.append((2 * j + 1 - b) % m)
            j = (2 * j + b) % m
        for blocks in itertools.product(words, repeat=R.ng):
            dep = sum(blocks, ())
            ok = ('s', j, c - dep[T - i0]) in kn
            for i in range(T):
                if not ok:
                    break
                d = c if i < i0 else dep[i - i0]
                ok = ('c', i + 1, sibs[i], c - d) in kn
            count += ok
    return count


if __name__ == '__main__':
    rng = random.Random(11)
    for params in ((2, 0, 3, 2, 2, 2), (2, 1, 2, 2, 2, 2), (3, 1, 3, 2, 3, 2), (2, 0, 5, 1, 2, 1)):
        R = DeBruijn(*params)
        bad = 0
        for q in (1, 2, 3, 5, 8):
            for _ in range(60):
                s = [R.sample(rng) for _ in range(q)]
                bad += R.covered(s) != brute(R, s)
        print(params, 'targets', int(R.total), 'mismatches against brute force:', bad)
