#!/usr/bin/env python3
"""A lighter provable-style bound for the tree-top ring, meant to be replayed in a proof kernel.

Compared with treetop_bound.py / ring_bound.py:

  * two signatures tracked on the route, not three (2,040 states for the 7/5/14 code instead
    of 12,240);
  * a signature beyond the two tracked ones becomes a STAND-IN: it is on the route as before
    (stays with chance 1/2 per layer) but at each layer it has to cover it is deep enough
    with the plain one-coordinate probability, independently of its other layers.  That is
    an upper bound because the coordinates of a uniform fixed-sum codeword are negatively
    associated (independent log-concave variables conditioned on their sum), and it replaces
    "waive the depth rule for the rest of the block";
  * no formal counters and no block tables: one pass over the layers for each number of
    signatures q, with a small bookkeeping state
        (stand-ins, ages, hold, f)
    ages: layers since each recently active signature last acted (up to four kept exactly);
    hold: further such signatures, charged the largest weight; f: what a
    computed-from-children event left pending;
  * a sibling computable from its children (step C) is charged x^2 (x = chance some
    signature is at a given node) with a factor for deeper witnesses, frees its layer, puts
    one stand-in on the route from the next layer, and its two signatures go to h, where
    they may return at any time at the largest weight.

Weights, in units of 1/m, of "this signature is at a given node of layer i":
  unused signature   ceil(2^i / m) / 2^i * m / (1 - 2^-i0), and at least the weight of a
                     signature older than three blocks;
  a0, a1             0     (cannot be back yet: Lemma N)
  a2, a3             the largest return weight their age allows (Lemma R)
  h                  the largest return weight of all.

Floating point, and counters are clamped at small caps (the clamped mass is reported).  This
is a prototype to see what the lighter structure costs in bits; it is not a certificate.
"""
import os, sys
from math import ceil, comb, exp, factorial, log, lgamma, log2
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
import ring_bound as RB

J_CAP, A_CAP, H_CAP = 4, 4, 4
# Prototype only: bookkeeping states lighter than this share of the heaviest are dropped (not
# sound; the dropped mass is reported).  0 keeps everything.
PRUNE = float(os.environ.get('PRUNE', '1e-12'))
_TABS = {}


def _tab(c, g, E):
    if (c, g, E) not in _TABS:
        t = RB.BlockTable(c, g, E, K=2)
        K = 2
        t.cov = [[t.B0[u][l] for l in range(K + 1)] for u in range(g)]
        t.unc = [[sum((t.Bn[u][e][l] for e in range(1, c + 1)), t.Bn[u][0][l]) for l in range(K + 1)] for u in range(g)]
        t.stray = [[sum((t.Bn[u][e][l] * (1.0 + t.tail[e]) for e in range(1, c + 1)), t.Bn[u][0][l] * (1.0 + t.tail[0]))
                    for l in range(K + 1)] for u in range(g)]
        t.allm = [[t.cov[u][l] + t.unc[u][l] for l in range(K + 1)] for u in range(g)]
        t.JJ = [t.J[u] @ t.J[u] for u in range(g)]
        t.nof = t.X.n_of
        # greedy[u][e]: the largest chance, over partial sums, that a codeword's coordinate u is >= e
        X = t.X
        t.greedy = []
        for u in range(g):
            best = [0.0] * (c + 1)
            for s_ in range(E + 1):
                dr = X._draw(g - u, s_)
                for e in range(c + 1):
                    best[e] = max(best[e], sum(p for d, p in dr if d >= e))
            t.greedy.append(best)
        t.uncE = [[[t.Bn[u][e][l] for l in range(K + 1)] for e in range(c + 1)] for u in range(g)]
        _TABS[(c, g, E)] = t
    return _TABS[(c, g, E)]


def coverage_bound(m, k, i0, D, c, g, E, q, stats=None, tree_code=None):
    """tree_code = (c, E) for the tree blocks if they use a different depth code from the ring
    (same block size).  Chains in the tree cost almost nothing to build, there being few nodes."""
    tR = _tab(c, g, E)
    tT = _tab(tree_code[0], g, tree_code[1]) if tree_code else tR
    assert (k - i0 + D + 1) % g == 0 and 2**k < m
    nb = (k - i0 + D + 1) // g                             # blocks; the tree may end inside one
    tb = (k - i0) // g                                    # blocks that lie wholly in the tree
    rb = nb - tb
    p0 = 2.0**-i0
    a = 1.0 / (2 * m)
    G1 = RB.first_return_plain(m)

    # Return weights by age in LAYERS since a signature last acted (Lemmas N and R): zero below
    # G1, then the exact worst-case weight for each gap, until it settles at `wfloor`, from
    # where the signature is counted with the unused ones.
    wfloor = max(RB.return_weight(m, G) for G in range(G1 + 4, G1 + 60))
    WIN = G1 + 3
    wl = [0.0] * (WIN + 1)
    for age in range(G1, WIN + 1):
        wl[age] = RB.return_weight(m, age)
    if os.environ.get('DIAG_W'):                          # diagnostics only, not a bound
        wl = [0.0] * G1 + [float(os.environ['DIAG_W'])] * (WIN + 1 - G1)
    wret = max(wl)
    C_AGE = 3                                             # a signature of a computed-from-children event is
                                                          # aged as if it had acted two layers earlier

    def wfresh(i):
        if os.environ.get('DIAG_F'):                      # diagnostics only: unused signatures weigh this
            return float(os.environ['DIAG_F'])
        return max(m * ceil(2**i / m) / 2**i / ((1 - p0) if i0 else 1.0), wfloor)

    clamp = [0.0]
    dropped = [0.0]

    def add(dst, key, vec):
        if key in dst:
            dst[key] += vec
        else:
            dst[key] = vec.copy()

    R_EXACT = int(os.environ.get('R_EXACT', '4'))        # signatures whose ages are kept exactly

    def step_ages(ages, hold, pend):
        """One layer on.  ages: sorted ages of up to R_EXACT signatures.  hold = (count, layers
        left): further signatures, charged the largest return weight until their window is
        over (the oldest are moved there, which costs least)."""
        new = sorted([x + 1 for x in ages if x + 1 <= WIN] + list(pend))
        hc, ht = hold
        ht = max(ht - 1, 0)
        if ht == 0:
            hc = 0
        while len(new) > R_EXACT:
            old = new.pop()                               # the oldest
            hc += 1
            ht = max(ht, WIN - old + 1)
        return tuple(new), (hc, ht)

    # Start.  n0 signatures share the target's first i0 bits: two tracked, the rest stand-ins.
    # State key: (stand-ins, ages of the signatures that stopped acting within WIN layers, f).
    t = tT if tb else tR
    pop = {}
    for n0 in range(1, q + 1):
        w = comb(q, n0) * p0**n0 * (1 - p0)**(q - n0)
        v = np.zeros(t.S); v[t.X.start[min(n0, 2)]] = w
        add(pop, (max(n0 - 2, 0), (), (0, 0), 0), v)

    total = 0.0
    for b in range(tb + rb):
        ring = b >= tb
        t = tR if ring else tT
        S, nof, c = t.S, t.nof, t.c
        isn = [np.asarray(nof == n, dtype=float) for n in range(3)]
        last_block = b == tb + rb - 1
        for u in range(g):
            layer = i0 + b * g + u                        # the step from this layer to the next
            if last_block and u == g - 1:                 # the bottom secret
                for (j, ages, hold, f), vec in pop.items():
                    total += float(vec.sum()) if (j or f == 1) else float(vec @ t.Bot)
                pop = {}
                break
            outside = layer >= k                          # helpers and joiners exist only in the ring
            c_ok = (layer >= k - 1) and not (last_block and u == g - 2) and not os.environ.get('NOC')
            wf = max(wfresh(layer), wfresh(layer + 1)) if (outside or c_ok) else 0.0
            wcap = max(wret, wf)                          # no signature weighs more than this
            nxt = {}
            for key, vec in pop.items():
                j, ages, hold, f = key
                # f: what a sibling computed from its children at the previous layer left
                # behind.  1: this layer is free.  2: one of its signatures steps onto the
                # route after this layer.  (The one next to the route is beside the sibling
                # with chance 1/2, and then frees it or reveals it; it steps onto the route
                # with chance 1/4; the other one is out of reach.)
                wsum = sum(wl[x] for x in ages) + hold[0] * wret
                F0 = q - j - len(ages) - hold[0]
                off = np.maximum(q - nof - j, 0.0)        # signatures off the route, per state
                pool = np.minimum(np.maximum(F0 - nof, 0.0) * wf + wsum, off * wcap)
                ev = pool * a
                x = pool / m
                s_ = 2 * x / (1 - 4 * x)
                pc = (x + s_ * s_)**2 * (off >= 2)        # needs two different signatures
                mid = {}                                  # key: (stand-ins, new ages for the next layer, f, need)
                for l in range(3):
                    lv = (1,) * l                         # tracked signatures that leave here
                    if f == 1:
                        add(mid, (j, lv, 0, 0), vec @ t.allm[u][l])
                        continue
                    add(mid, (j, lv, f, 0), vec @ t.cov[u][l])
                    if c_ok:                              # computable from its children
                        yc = (vec * pc) @ t.unc[u][l]
                        if f == 0:
                            add(mid, (j, lv + (C_AGE, C_AGE), 1, 0), 0.5 * yc)
                            add(mid, (j, lv + (C_AGE,), 2, 0), 0.25 * yc)
                            add(mid, (j, lv + (C_AGE, C_AGE), 0, 0), 0.25 * yc)
                        else:                             # a second one on top of a pending joiner: be generous
                            add(mid, (j + 2, lv, 1, 0), yc)
                    if outside and not os.environ.get('NOSTRAY'):
                        add(mid, (j, lv + (1,), f, 0), (vec * ev) @ t.stray[u][l])
                    if j:                                 # stand-ins: decided when they are thinned
                        for e in range(c + 1):
                            y = vec @ t.uncE[u][e][l]
                            if y.any():
                                add(mid, (j, lv, f, e + 1), y)
                for (jj, pend, ff, need), y in mid.items():
                    for kk in range(jj + 1):              # stand-ins: kk stay
                        w = comb(jj, kk) / 2.0**jj
                        if need and kk == jj:             # none left: one of them must be deep enough
                            w *= 1.0 - (1.0 - t.tail[need - 1])**jj
                        z = y * w
                        forced = 1 if (ff == 2 and f == 2) else 0     # the pending signature arrives now
                        nf = 0 if forced else ff
                        pend2 = pend + (1,) * (jj - kk)
                        nages, nhold = step_ages(ages, hold, pend2)
                        if not outside and not forced:
                            add(nxt, (kk, nages, nhold, nf), z)
                            continue
                        F1 = q - kk - len(ages) - hold[0] - len(pend2)
                        off2 = np.maximum(q - nof - kk, 0.0)
                        ev2 = np.minimum(np.maximum(F1 - nof, 0.0) * wf + wsum, off2 * wcap) * a
                        for nj in ((0, 1, 2, 3) if (outside and not os.environ.get('NOJOIN')) else (0,)):
                            zz = z if nj == 0 else z * ev2**nj / factorial(nj) * (np.exp(ev2) if nj == 3 else 1.0) * (off2 >= nj)
                            tot = nj + forced
                            if tot == 0:
                                add(nxt, (kk, nages, nhold, nf), zz)
                                continue
                            for n in range(3):
                                part = zz * isn[n]
                                if not part.any():
                                    continue
                                tr = min(tot, 2 - n)
                                if tr == 1:
                                    part = part @ t.J[u]
                                elif tr == 2:
                                    part = part @ t.JJ[u]
                                add(nxt, (kk + tot - tr, nages, nhold, nf), part)
            pop = nxt
            if PRUNE and pop:
                top = max(float(v.sum()) for v in pop.values())
                for kk_ in [kk_ for kk_, v in pop.items() if float(v.sum()) < PRUNE * top]:
                    dropped[0] += float(pop.pop(kk_).sum())
        if pop:                                           # block boundary
            aged = {}
            for (j, ages, hold, f), vec in pop.items():
                # A new block starts a new codeword, so a stand-in can be tracked again from
                # here: move stand-ins into free tracked places.  (All mass sits on the start
                # states at a block boundary.)
                tn = tR if b + 1 >= tb else tT            # the next block's code
                for n in range(3):
                    w = float(vec[t.X.start[n]])
                    if not w:
                        continue
                    up = min(j, 2 - n)
                    key = (j - up, ages, hold, f)
                    if key not in aged:
                        aged[key] = np.zeros(tn.S)
                    aged[key][tn.X.start[n + up]] += w
            pop = aged
    if stats is not None:
        stats['clamped'] = clamp[0]
        stats['dropped'] = dropped[0]
    return min(1.0, total)


if __name__ == '__main__':
    import time
    args = [int(x) for x in sys.argv[1:8]] if len(sys.argv) > 7 else [1693, 10, 5, 39, 7, 5, 14]
    qs = [int(x) for x in sys.argv[8:]] or [1, 2, 3, 4, 6, 8]
    m, k, i0, D, c, g, E = args
    TREE = tuple(int(x) for x in os.environ['TREE'].split(',')) if os.environ.get('TREE') else None
    print(f'm={m} tree depth {k} plain {i0} ring layers {D} c={c} g={g} E={E}, light bound', flush=True)
    for q in qs:
        t0 = time.time(); st = {}
        v = coverage_bound(m, k, i0, D, c, g, E, q, st, tree_code=TREE)
        print(f'   q={q:3d}  bound {-log2(v):7.2f}   clamped 2^{log2(st["clamped"]) if st["clamped"] else float("-inf"):.1f}, dropped 2^{log2(st["dropped"]) if st["dropped"] else float("-inf"):.1f}'
              f'   ({time.time() - t0:.0f}s)', flush=True)
