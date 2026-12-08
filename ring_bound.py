#!/usr/bin/env python3
"""Upper bound on the ring's coverage probability C(q), built to be provable.

ring_exact.py computes an *approximation*: it pretends signatures off the target's route sit
at uniform, independent places at every layer and it drops states with more than nmax
signatures on the route.  This module computes a number that is meant to be a true upper
bound.  It keeps the part of ring_exact.py that is exact and replaces every approximation by
an inequality.  BOUND.md states the lemmas and says which are proved and which only checked.

Exact part (unchanged): a signature that is on the target's route follows it with chance 1/2
per layer, independently, and its depths are a uniform fixed-sum pattern per block.

Inequalities:
  U  union bound.  Every event "some signature off the route does X at this layer" is charged
     its expected number of occurrences, S / (2m) per event type, with no discount for the
     events that did not happen.  S counts the signatures that could do it (see N and R).
  N  no early return.  A signature that left the route, or helped from beside it, is at least
     two offsets away from it at the next layer and cannot act again for G0 - 1 layers, where
     G0 is the least G with 5 * 2^G >= m + 1.
  R  late return.  After that its chance to be at a given node is at most CRET / m (CRET = 4).
     With F signatures that never acted and A that acted at least G0 layers ago,
     S = F + CRET * A.
  W  overflow.  When more than K signatures are on the route, the depth rule is waived for the
     rest of the block: every signature on the route then covers its layer whatever the
     depths.  Only their number is tracked from there to the end of the block.
  C  a sibling computable from its two children with no signature passing through it needs two
     signatures at two given nodes of one layer.  It is charged p^2, p = q / m, frees its
     layer, and frees the next layer and puts a signature on the route there; each further
     layer of the same kind costs 4p.  The signatures involved count double under R.
  T  top.  The top-tree condition is relaxed to its lowest level: a signature starts at the
     target's start node, or the neighbouring leaf is known (a signature starts there, it is
     padding, or it is computable).  A signature that starts at the neighbouring leaf is one
     offset from the route at layer 0, so it frees that layer (chance 1/2) or joins the route
     there (chance 1/4); both are included.

Organisation.  One block of g layers is propagated with formal counters instead of numbers:
r1, r2 count the outside events before / from coordinate ustar, rc the power of p.  The result
is a table of coefficients that depends only on the depth code (c, g, E), on K and on ustar.
An estimate for given q and m is then a small sum over block-boundary states
(signatures on the route, available returners, recent actors, pending C flag).
"""
import os
import pickle
import sys
from math import ceil, comb, factorial, log2

import numpy as np
from scipy import sparse

from ring_exact import RingExact

# What a C event has already settled for the coming coordinate.  A C event at layer i needs
# two signatures beside the sibling at layer i + 1.  One of them is one offset from the route
# there, so at layer i + 1 it frees the layer (chance 1/2 over the target's next bit and its
# own), joins the route (1/4) or does nothing (1/4).  A deeper witness (one more signature per
# layer, at most four shapes per layer, next to the route with chance 1/2) repeats this one
# layer further down at cost 2p.
#   0 nothing             1 free                2 a signature joins
#   3 free, chain open    4 joins, chain open   5 nothing, chain open
#   6 free and joins, chain open at double cost (two C events overlap; also the top)
FLAGS = 7
VERSION = 7


def first_return(m):
    """G0: no used signature can act again fewer than G0 layers after it last acted."""
    G = 0
    while 5 * 2**G < m + 1:
        G += 1
    return G


class BlockTable:
    """Coefficient tables for one depth code."""

    def __init__(self, c, g, E, K=3, Nc=12, RT=6, RW=20, RC=24, EA=4, EB=7):
        self.c, self.g, self.E, self.K, self.Nc = c, g, E, K, Nc
        # RT: most outside events in a block for which depths stay tracked (beyond that the
        # block is waived); RW: largest exponent counted exactly (S a < 1, so capping the
        # exponent there only raises the bound); EA: cap on the count of early finishers
        # RC: largest power of p counted exactly.  A C chain multiplies the number of options
        # at every layer it stays open, so the cap must be high enough that p^RC is negligible
        # against anything it could multiply.
        # EB: cap on the second finisher counter (finished at a coordinate <= ue1)
        self.RT, self.RW, self.RC, self.EA, self.EB = RT, RW, RC, EA, EB
        self.R1 = self.R2 = RW
        X = self.X = RingExact(3, c, g, E, nmax=K, shared=True)     # m plays no part in the tables
        S = self.S = X.S
        n_of = X.n_of

        def split(M):
            """M by the number of signatures that leave the route in the step."""
            co = M.tocoo()
            lv = n_of[co.row] - n_of[co.col]
            assert (lv >= 0).all()
            return [sparse.csr_matrix((co.data[lv == l], (co.row[lv == l], co.col[lv == l])), shape=M.shape)
                    for l in range(K + 1)]
        self.B0 = [split(X.A0[u][0][0]) for u in range(g)]
        self.Bn = [[split(X.A0[u][0][e + 1] - X.A0[u][0][e]) for e in range(c + 1)] for u in range(g)]
        self.Bot = X.Bot
        cnt, N = X.cnt, X.N
        self.J = []
        for u in range(g):
            last = (u == g - 1)
            pre = [cnt[u + 1][s] * cnt[g - u - 1][E - s] / N for s in range(E + 1)]
            jr, jc, jv = [], [], []
            for ti, (st2, sums2) in enumerate(X.states):
                if len(sums2) + 1 > K:
                    continue
                if last:
                    if ti == X.start[len(sums2)]:
                        jr.append(ti); jc.append(X.start[len(sums2) + 1]); jv.append(1.0)
                else:
                    for s2 in range(E + 1):
                        if pre[s2]:
                            jr.append(ti)
                            jc.append(X.index[(st2, tuple(sorted(sums2 + (s2,))))])
                            jv.append(pre[s2])
            self.J.append(sparse.csr_matrix((jv, (jr, jc)), shape=(S, S)))
        self.tail = [1.0 - (X.Fd[e - 1] if e else 0.0) for e in range(c + 1)]    # P(depth >= e)
        self.isn = np.stack([np.asarray(n_of == n, dtype=float) for n in range(K + 1)], axis=1)
        # thin[l][n, k]: n on the route, l leave, k = n - l stay
        self.thin = np.zeros((Nc + 1, Nc + 1, Nc + 1))
        for n in range(Nc + 1):
            for k in range(n + 1):
                self.thin[n - k, n, k] = comb(n, k) / 2.0**n
        self.shape = (RW + 1, RW + 1, RC + 1, FLAGS, EA + 1, EB + 1)
        self.nI = int(np.prod(self.shape))
        self._cache = {}
        self._arr = {}

    def idx(self, r1, r2, rc, f, ea, eb):
        return int(np.ravel_multi_index((min(r1, self.RW), min(r2, self.RW), min(rc, self.RC), f,
                                         min(ea, self.EA), min(eb, self.EB)), self.shape))

    # ---------------------------------------------------------------- one coordinate

    def _step(self, u, T, W, full, late, count_a, count_b, allow_c=True):
        """T: {i: vector over tracked states}; W[i, count]; full[i]; i = (r1, r2, rc, flag, ea).
        late: outside events at this coordinate are counted in r2.  count_a / count_b:
        signatures that finish acting at this coordinate (helpers, and those that leave the
        route) are counted in ea / eb."""
        count_early = count_a or count_b
        K, Nc, c = self.K, self.Nc, self.c
        nI, S = self.nI, self.S
        live = sorted(set(T) | set(int(i) for i in np.nonzero(W.any(axis=1))[0]))
        trk = [i for i in live if i in T]
        pos = {i: k for k, i in enumerate(trk)}
        LV = range(K + 1) if count_early else (0,)
        Y0 = Yun = Ystray = None
        if trk:
            Tl = sparse.csr_matrix(np.stack([T[i] for i in trk]))

            def app(mats):                               # by leavers, or all together
                if count_early:
                    return [(Tl @ M).toarray() for M in mats]
                return [(Tl @ sum(mats[1:], mats[0])).toarray()]
            Y0 = app(self.B0[u])
            Yn = [app(self.Bn[u][e]) for e in range(c + 1)]
            Yun = [sum(Yn[e][l] for e in range(c + 1)) for l in range(len(LV))]
            Ystray = [sum(Yn[e][l] * (1.0 + self.tail[e]) for e in range(c + 1)) for l in range(len(LV))]
        Wpos = W.copy(); Wpos[:, 0] = 0.0
        if count_early:
            Wth = [Wpos @ self.thin[l] for l in range(Nc + 1)]     # by leavers
        else:
            Wth = [Wpos @ self.thin.sum(axis=0)]
        preT = [{}, {}]                                 # after the coverage decision, by forced joiner
        preW = [np.zeros((nI, Nc + 1)), np.zeros((nI, Nc + 1))]

        for i in live:
            r1, r2, rc, f, ea, eb = (int(x) for x in np.unravel_index(i, self.shape))
            forced = 1 if f in (2, 4, 6) else 0
            k = pos.get(i)

            def after(coef, drc=0, new_c=False):
                """Flags for the next coordinate: [(flag, coefficient, extra power of p)]."""
                if new_c:
                    if f in (0, 1, 2):
                        return [(3, 0.5 * coef, drc), (4, 0.25 * coef, drc), (5, 0.25 * coef, drc)]
                    return [(6, coef, drc)]                     # a chain was already open
                if f in (0, 1, 2):
                    return [(0, coef, drc)]
                if f == 6:
                    return [(0, coef, drc), (6, 4.0 * coef, drc + 1)]
                return [(0, coef, drc), (3, 1.0 * coef, drc + 1), (4, 0.5 * coef, drc + 1), (5, 0.5 * coef, drc + 1)]

            def put(r1_, r2_, rc_, fin, y, wrow, opts):
                # fin: signatures that finish acting at this coordinate
                ea_, eb_ = ea + (fin if count_a else 0), eb + (fin if count_b else 0)
                for fl, coef, drc in opts:
                    j = self.idx(r1_, r2_, rc_ + drc, fl, ea_, eb_)
                    if y is not None:
                        if r1_ + r2_ <= self.RT:
                            if j in preT[forced]:
                                preT[forced][j] += coef * y
                            else:
                                preT[forced][j] = coef * y
                        else:                           # too many events to keep depths: waive
                            preW[forced][j, :K + 1] += coef * (y @ self.isn)
                    if wrow is not None and wrow.any():
                        preW[forced][j] += coef * wrow

            w0 = np.zeros(Nc + 1); w0[0] = W[i, 0]      # waived, nobody on the route
            hel = 1 if count_early else 0               # a helper finishes at this coordinate
            e1 = (r1, r2 + 1) if late else (r1 + 1, r2)
            for li in range(max(len(LV), len(Wth))):
                lv = li if count_early else 0           # leavers counted into ea
                yk = (lambda arr: arr[li][k] if (arr is not None and k is not None and li < len(LV)) else None)
                wth = Wth[li][i] if li < len(Wth) else None
                first = (li == 0)
                if f in (1, 3, 6):                      # this coordinate is free
                    y = None if yk(Y0) is None else yk(Y0) + yk(Yun)
                    wr = None if wth is None else wth + (w0 if first else 0.0)
                    put(r1, r2, rc, lv, y, wr, after(1.0))
                    continue
                put(r1, r2, rc, lv, yk(Y0), wth, after(1.0))                         # the route covers it
                # an outsider frees it or reveals deep enough
                put(e1[0], e1[1], rc, lv + hel, yk(Ystray), 2.0 * w0 if first else None, after(1.0))
                if allow_c:                             # computable from two children
                    put(r1, r2, rc, lv, yk(Yun), w0 if first else None, after(1.0, drc=2, new_c=True))

        nT, nW, nfull = {}, np.zeros((nI, Nc + 1)), full.copy()
        Ju = self.J[u]
        JMAX = Nc + 1                                   # joiners at one layer counted one by one
        for forced in (0, 1):
            rows = sorted(preT[forced])
            if rows:
                Pm = np.stack([preT[forced][i] for i in rows])
                PJs = sparse.csr_matrix(Pm) @ Ju
                PJ = PJs.toarray()
                PJJ = (PJs @ Ju).toarray()
                mass = Pm @ self.isn                    # [row, n]: tracked mass by count on the route
            rpos = {i: k for k, i in enumerate(rows)}
            wrows = set(int(i) for i in np.nonzero(preW[forced].any(axis=1))[0])
            for i in sorted(set(rows) | wrows):
                r1, r2, rc, f, ea, eb = (int(x) for x in np.unravel_index(i, self.shape))
                k = rpos.get(i)
                wrow = preW[forced][i]
                tmass = (float(mass[k].sum()) if k is not None else 0.0) + float(wrow.sum())
                for jj in range(0, JMAX + 1):           # jj paid joiners, weight (S a)^jj / jj!
                    coef = 1.0 / factorial(jj)
                    jt = jj + forced                    # joiners in all
                    nr1, nr2 = (r1, r2 + jj) if late else (r1 + jj, r2)
                    dst = self.idx(nr1, nr2, rc, f, ea, eb)
                    if k is not None:
                        keep = jt <= 2 and nr1 + nr2 <= self.RT
                        if keep:
                            vec = Pm[k] if jt == 0 else (PJ[k] if jt == 1 else PJJ[k])
                            if dst in nT:
                                nT[dst] += coef * vec
                            else:
                                nT[dst] = coef * vec
                        for n in range(K + 1):
                            if mass[k, n] and (not keep or n + jt > K):
                                if n + jt <= Nc:
                                    nW[dst, n + jt] += coef * mass[k, n]
                                else:
                                    nfull[dst] += coef * mass[k, n]
                    if wrow.any():
                        if jt <= Nc:
                            nW[dst, jt:] += coef * wrow[:Nc + 1 - jt]
                            nfull[dst] += coef * wrow[Nc + 1 - jt:].sum()
                        else:
                            nfull[dst] += coef * wrow.sum()
                # more joiners than that at one layer: sum_{j > JMAX} x^j / j! <= 3 x^(JMAX+1) / (JMAX+1)!
                nr1, nr2 = (r1, r2 + JMAX + 1) if late else (r1 + JMAX + 1, r2)
                nfull[self.idx(nr1, nr2, rc, f, ea, eb)] += 3.0 / factorial(JMAX + 1) * tmass
        return nT, nW, nfull

    # ---------------------------------------------------------------- one block

    def block(self, n0, f0, ustar, ue, ub, last):
        """Coefficients for a block that starts with n0 signatures on the route and flag f0.
        ustar: outside events from this coordinate on are counted in r2.  ue, ub: signatures
        that finish acting at a coordinate <= ue are counted in ea, <= ub in eb (-1: none).
        Interior block: ({(r1, r2, rc, ea, eb, n1, f1): coef}, {(r1, r2, rc): lost}).
        Last block:     ({(r1, r2, rc): coef}, same)."""
        key = (n0, f0, ustar, ue, ub, last)
        if key in self._cache:
            return self._cache[key]
        import time as _time
        _t0 = _time.time()
        K, Nc, g, X = self.K, self.Nc, self.g, self.X
        T, W, full = {}, np.zeros((self.nI, Nc + 1)), np.zeros(self.nI)
        i0 = self.idx(0, 0, 0, f0, 0, 0)
        if n0 <= K:
            T[i0] = np.zeros(self.S); T[i0][X.start[n0]] = 1.0
        else:
            W[i0, n0] = 1.0
        out = {}
        for u in range(g):
            if last and u == g - 1:
                val = W[:, 1:].sum(axis=1)
                for i, vec in T.items():
                    val[i] += float(vec @ self.Bot)
                for i in np.nonzero(val)[0]:
                    r1, r2, rc, f, ea, eb = (int(x) for x in np.unravel_index(i, self.shape))
                    out[(r1, r2, rc)] = out.get((r1, r2, rc), 0.0) + float(val[i])
                break
            T, W, full = self._step(u, T, W, full, late=(u >= ustar), count_a=(u <= ue), count_b=(u <= ub),
                                    allow_c=not (last and u == g - 2))
        else:
            for i in sorted(set(T) | set(int(x) for x in np.nonzero(W.any(axis=1))[0])):
                r1, r2, rc, f, ea, eb = (int(x) for x in np.unravel_index(i, self.shape))
                for n in range(Nc + 1):
                    v = (T[i][X.start[n]] if (n <= K and i in T) else 0.0) + W[i, n]
                    if v:
                        kk = (r1, r2, rc, ea, eb, n, f)
                        out[kk] = out.get(kk, 0.0) + float(v)
        lost = {}
        for i in np.nonzero(full)[0]:
            r1, r2, rc, f, ea, eb = (int(x) for x in np.unravel_index(i, self.shape))
            lost[(r1, r2, rc)] = lost.get((r1, r2, rc), 0.0) + float(full[i])
        self._cache[key] = (out, lost)
        if os.environ.get('BOUND_VERBOSE'):
            print(f'      [table {key}: {len(out)} entries, {_time.time() - _t0:.0f}s]', file=sys.stderr, flush=True)
        if getattr(self, '_path', None):
            pickle.dump(self._cache, open(self._path, 'wb'))
        return out, lost


_TABLES = {}


def table(c, g, E, K=3, cache_dir=None):
    key = (c, g, E, K)
    if key not in _TABLES:
        cache_dir = cache_dir or os.path.dirname(os.path.abspath(__file__))
        path = os.path.join(cache_dir, f'bound_table_v{VERSION}_c{c}_g{g}_E{E}_K{K}.pkl')
        _TABLES[key] = BlockTable(c, g, E, K)
        if os.path.exists(path):
            _TABLES[key]._cache = pickle.load(open(path, 'rb'))
        _TABLES[key]._path = path
    return _TABLES[key]


def first_return_plain(m):
    """As first_return, for signatures that left the route or helped from beside it (at most
    two offsets away afterwards): least G with 3 * 2^G >= m + 1."""
    G = 0
    while 3 * 2**G < m + 1:
        G += 1
    return G


def return_weight(m, G):
    """Largest chance, in units of 1/m, that a signature which last acted G layers ago is at a
    given node beside the route: its 2^(G-1) possible positions are distinct integers, at
    most ceil(2^(G-1) / m) of them in one residue class."""
    L = G - 1
    return m * ceil(2**L / m) / 2**L


def coverage_bound(m, D, c, g, E, q, K=3, tab=None, use_c=True, use_top=True,
                   returns=True, merge=1e-4, init=None, fresh=None, prune=0.0, simple=False):
    """Upper bound on C(q) for the ring (m, D, c, g, E) with one chain per node.

    Returns.  G1 = first_return_plain(m).  A signature that finished acting at coordinate u'
    of a block can act again at coordinate u of the block b blocks later only if the gap
    b g + u - u' is at least G1, and then with weight return_weight(m, gap).  The bound keeps
      * three classes of finishers per block: c0 = coordinates [0, ue0], the only ones that can
        return b1 blocks later; c1 = (ue0, ue1]; c2 = the last coordinate, which cannot return
        at the early level of the block b1 + 1 later;
      * two levels of coordinates per block: early [0, ustar) and late [ustar, g).
    For each age, class and level it uses the largest weight over the gaps that class and
    level allow, and zero when all of them are below G1.  Classes are kept for ages up to
    b1 + 1, merged for age b1 + 2, and everything older sits in A.

    Block-boundary state: (n, pipe, old, A, flag); pipe[b-1] = (c0, c1, c2) for age b.
    A fourth class per age holds signatures whose finishing coordinate is not tracked; it
    gets the largest weight of the three at each level.  Light states are moved into it,
    which only raises the bound.  ('M', X) is the catch-all for states whose counters ran
    past their caps: X signatures that may return at the largest weight from then on."""
    # init, fresh: for structures whose top is not a ring (golf/treetop_bound.py).  init is
    # (states at the first ring block -> mass, mass already lost); it replaces the start-node
    # and top-tree terms.  fresh(b) gives the weight, in units of 1/m, of a signature that has
    # not acted, at the early and late level of ring block b (1 for the plain ring, Lemma P).
    tab = tab or table(c, g, E, K)
    fw = [1.0, 1.0]
    ng = (D + 1) // g
    assert ng * g == D + 1 and ng >= 1
    G1 = first_return_plain(m)
    assert first_return(m) >= g, 'a used signature must not be able to return within its own block'
    b1 = max(1, ceil((G1 - (g - 1)) / g))
    d = G1 - b1 * g                                       # at age b1: legal iff u >= u' + d
    assert 0 <= d <= g - 1
    ue0 = g - 1 - d
    ue1 = max(g - 2, ue0)
    ustar = max(d - 1, 0)
    a, p = 1.0 / (2 * m), q / m
    ncached = len(tab._cache)
    P = b1 + 1                                             # ages with classes
    classes = ((0, ue0), (ue0 + 1, ue1), (ue1 + 1, g - 1))
    levels = ((0, ustar - 1), (ustar, g - 1))

    def wt(b, cls, lv):
        """Largest weight for a finisher of class `cls`, b blocks back, at level `lv`."""
        (alo, ahi), (ulo, uhi) = cls, lv
        if not returns or alo > ahi or ulo > uhi or b * g + uhi - alo < G1:
            return 0.0
        return return_weight(m, max(G1, b * g + ulo - ahi))
    WC = [[[wt(b, cls, lv) for lv in levels] for cls in classes] for b in range(1, P + 1)]
    for row in WC:                                         # a fourth class: finishing coordinate unknown
        row.append([max(row[k][lv] for k in range(3)) for lv in (0, 1)])
    WO = [wt(P + 1, (0, g - 1), lv) for lv in levels]      # age b1 + 2, classes merged
    WA = max(wt(P + 2, (0, g - 1), lv) for lv in levels)   # older
    wmax = max([WA] + WO + [x for bb in WC for cc in bb for x in cc])
    info = dict(G1=G1, b1=b1, ue0=ue0, ue1=ue1, ustar=ustar, WC=WC, WO=WO, WA=WA)
    if os.environ.get('BOUND_VERBOSE'):
        print(f'      [returns: {info}]', file=sys.stderr, flush=True)

    def pools(n, pipe, old, A, rec=0):
        """(early weight, late weight, signatures off the route that have not acted in this
        block).  Outside events in one block are by different signatures (Lemma N)."""
        free = max(q - n - rec, 0)
        if pipe == 'M':
            F = max(free - A, 0)
            return F * fw[0] + wmax * A, F * fw[1] + wmax * A, free
        used = n + A + old + sum(sum(x) for x in pipe) + rec
        F = max(q - used, 0)
        s = [F * fw[lv] + WA * A + WO[lv] * old for lv in (0, 1)]
        for b in range(P):
            for k in range(4):
                for lv in (0, 1):
                    s[lv] += WC[b][k][lv] * pipe[b][k]
        return s[0], s[1], free

    def event_weights(se, sl, free):
        """Arrays w1[r1], w2[r2], wc[rc]: weights of r1 early and r2 late outside events and of
        rc signatures in C chains, all by different signatures.  Each signature weighs at
        least 1, so after k have been used the remaining weight is at most S - k."""
        w1 = np.cumprod([1.0] + [max(se - k, 0.0) * a for k in range(tab.RW)])
        w2 = np.cumprod([1.0] + [max(sl - k, 0.0) * a for k in range(tab.RW)])
        wc = np.cumprod([1.0] + [((free - k) * max(fw) / m if (use_c and free > k) else 0.0)
                                 for k in range(tab.RC)])
        return w1, w2, wc

    def arrays(n, f, last):
        """The block table for (n, f) as numpy columns, cached on the table object."""
        key = ('arr', n, f, ustar, ue0, ue1, last)
        if key not in tab._arr:
            out, lost = tab.block(n, f, ustar, ue0, ue1 if ue1 > ue0 else -1, last)
            ks = np.array(list(out.keys()), dtype=np.int64).reshape(len(out), -1)
            vs = np.array(list(out.values()))
            lk = np.array(list(lost.keys()), dtype=np.int64).reshape(len(lost), 3)
            lv = np.array(list(lost.values()))
            tab._arr[key] = (ks, vs, lk, lv)
        return tab._arr[key]

    two = ue1 > ue0                                        # is there a class c1 at all

    def advance(state, mass, last, rec=0):
        n, pipe, old, A, f = state
        se, sl, free = pools(n, pipe, old, A, rec)
        w1, w2, wc = event_weights(se, sl, free)
        ks, vs, lk, lv = arrays(n, f, last)
        tot_lost = 0.0
        if len(lk):
            ok = (lk[:, 0] + lk[:, 1] + lk[:, 2]) <= free
            tot_lost = mass * float((lv * w1[lk[:, 0]] * w2[lk[:, 1]] * wc[lk[:, 2]] * ok).sum())
        if not len(ks):
            return ({} if not last else 0.0), tot_lost
        r1, r2, rc = ks[:, 0], ks[:, 1], ks[:, 2]
        w = mass * vs * w1[r1] * w2[r2] * wc[rc] * ((r1 + r2 + rc) <= free)
        if last:
            return float(w.sum()), tot_lost
        ea, eb, n1, f1 = ks[:, 3], ks[:, 4], ks[:, 5], ks[:, 6]
        capped = (r1 >= tab.RW) | (r2 >= tab.RW) | (rc >= tab.RC) | (ea >= tab.EA) | (eb >= tab.EB)
        rs = np.minimum(r1 + r2, 2 * tab.RW)
        code = (((((n1 * FLAGS + f1) * (2 * tab.RW + 1) + rs) * (tab.RC + 1) + rc) * (tab.EA + 1) + ea)
                * (tab.EB + 1) + eb) * 2 + capped
        nz = w > 0
        uniq, inv = np.unique(code[nz], return_inverse=True)
        sums = np.bincount(inv, weights=w[nz])
        res = {}
        for cd, wsum in zip(uniq.tolist(), sums.tolist()):
            cap_flag = cd % 2; cd //= 2
            eb_ = cd % (tab.EB + 1); cd //= (tab.EB + 1)
            ea_ = cd % (tab.EA + 1); cd //= (tab.EA + 1)
            rc_ = cd % (tab.RC + 1); cd //= (tab.RC + 1)
            rs_ = cd % (2 * tab.RW + 1); cd //= (2 * tab.RW + 1)
            f1_ = cd % FLAGS; n1_ = cd // FLAGS
            cap = max(q - n1_, 0)                  # nobody is both on and off the route
            # signatures that acted in this block and are off the route at its end
            acted = min(cap, max(n + rec + rs_ - n1_, 0))
            if pipe == 'M' or cap_flag:
                tot = (A if pipe == 'M' else A + old + sum(sum(x) for x in pipe))
                st = (n1_, 'M', 0, min(tot + acted + rc_, cap), f1_)
            else:
                k0 = min(ea_, acted)
                k1 = min(max(eb_ - ea_, 0), acted - k0) if two else 0
                newest = (k0, k1, acted - k0 - k1, 0)
                rest = list(pipe[:-1])
                # A signature in a C chain at layer j ends at most eight offsets of layer
                # j + 1 from the route: where a helper that acted at layer j - 1 would be.
                # So it is aged as if it had acted in the block before this one, at an
                # unknown coordinate (the fourth class).
                cc = min(rc_, cap)
                if rest:
                    x = rest[0]
                    rest[0] = (x[0], x[1], x[2], min(x[3] + cc, cap))
                    npipe = (newest,) + tuple(rest)
                    nold = min(sum(pipe[-1]), cap)
                else:
                    npipe = (newest,)
                    nold = min(sum(pipe[-1]) + cc, cap)
                st = (n1_, npipe, nold, min(A + old, cap), f1_)
                if simple:
                    # Fewer states, bound only raised: finishing coordinates are forgotten (the
                    # fourth class has the largest weight), and a signature older than the
                    # classed ages goes back among those that have not acted, whose weight is
                    # raised to cover it (see where fw is set).
                    st = (n1_, tuple((0, 0, 0, sum(x)) for x in npipe), 0, 0, f1_)
            res[st] = res.get(st, 0.0) + wsum
        return res, tot_lost

    pipe0 = tuple([(0, 0, 0, 0)] * P)
    pop, lost = {}, 0.0
    for n in range(1, q + 1):                              # n signatures start at the start node
        w = comb(q, n) / float(m)**n
        if n > tab.Nc:
            lost += w
        else:
            pop[(n, pipe0, 0, 0, 0)] = w
    # nobody starts there; the neighbouring leaf is known some other way.  rec signatures
    # act at layer 0 and are charged to block 0.
    p3 = q * (q - 1) * (q - 2) / m**3 if use_c else 0.0
    extra = [((0, pipe0, 0, 0, 1), p / 2, 1),              # neighbour helps at layer 0
             ((0, pipe0, 0, 0, 2), p / 4, 1),              # neighbour steps onto the route
             ((0, pipe0, 0, 0, 0), p / 4, 1),
             ((0, pipe0, 0, 0, 0), 1.0 / m, 0),            # neighbour is padding
             ((0, pipe0, 0, 0, 6), 2 * p3, min(3, q))]     # neighbour computable: three signatures
    if not use_top:
        extra = []
    if init is not None:
        pop, lost = dict(init[0]), init[1]
        extra = []
    total = 0.0
    for b in range(ng):
        last = (b == ng - 1)
        if fresh is not None:
            fw[:] = fresh(b, ustar)
        if simple:
            fw[:] = [max(fw[lv], WO[lv], WA) for lv in (0, 1)]
        nxt = {}
        items = [(s_, w, 0) for s_, w in pop.items()] + (extra if b == 0 else [])
        for state, mass, rec in items:
            if not mass:
                continue
            res, l = advance(state, mass, last, rec)
            lost += l
            if last:
                total += res
            else:
                for st, w in res.items():
                    nxt[st] = nxt.get(st, 0.0) + w
        if not last and nxt and merge:
            top = max(nxt.values())
            merged = {}
            for st, w in nxt.items():
                if w < merge * top and st[1] != 'M':
                    # forget the finishing coordinates of a light state: every age keeps its
                    # count, under the class that weighs most at each level
                    n1, pipe, old, A, f1 = st
                    st = (n1, tuple((0, 0, 0, sum(x)) for x in pipe), old, A, f1)
                merged[st] = merged.get(st, 0.0) + w
            nxt = merged
        if not last and nxt and prune:
            # The lightest states, up to a share `prune` of the mass, lose their ages too: all
            # their used signatures may return at the largest weight (the catch-all 'M').
            # That only raises the bound, and keeps the number of states from growing with q.
            tot_mass = sum(nxt.values())
            acc, pruned = 0.0, {}
            for st, w in sorted(nxt.items(), key=lambda kv: kv[1]):
                if st[1] != 'M' and acc + w <= prune * tot_mass:
                    acc += w
                    n1, pipe, old, A, f1 = st
                    st = (n1, 'M', 0, min(A + old + sum(sum(x) for x in pipe), max(q - n1, 0)), f1)
                pruned[st] = pruned.get(st, 0.0) + w
            nxt = pruned
        if os.environ.get('BOUND_VERBOSE'):
            print(f'      [block {b}: {len(nxt)} states]', file=sys.stderr, flush=True)
        pop = nxt
    return min(1.0, total + lost)


if __name__ == '__main__':
    import time
    sets = [('validation instance', 509, 11, 4, 6, 6, (1, 2, 8, 24), {2: 35.427, 8: 30.361, 24: 25.159}),
            ('1x set', 1019, 44, 6, 5, 12, (1, 2, 4, 8, 16, 32), {}),
            ('8x set', 16381, 44, 4, 5, 8, (1, 8, 32, 128, 256), {})]
    for name, m, D, c, g, E, qs, ref in sets[:1]:
        t = time.time()
        tab = table(c, g, E)
        X = RingExact(m, c, g, E, nmax=3, shared=True)
        ng = (D + 1) // g
        print(f'## {name}: m={m} D={D} c={c} g={g} E={E}  first possible return after {first_return(m)} layers',
              flush=True)
        for q in qs:
            b = -log2(coverage_bound(m, D, c, g, E, q, tab=tab))
            cnt = -log2(X.coverage(q, {ng}, m)[ng])
            s = f'   sampled {ref[q]:.2f}' if q in ref else ''
            print(f'   q={q:4d}  bound {b:7.2f}   count, 3 tracked {cnt:7.2f}   bound - count {b - cnt:+5.2f}{s}'
                  f'   ({time.time() - t:.0f}s)', flush=True)
