#!/usr/bin/env python3
"""Stateless SHRINCS parameter search at a 2^40 signature budget.

Objective: smallest signature such that
  * signing costs at most BUDGET_FACTOR x the BIP draft's stateless signing, and
  * after 2^40 signatures one forgery attempt succeeds with probability <= 2^-128.

Costs are SHA-256 compressions, using the cost model of
BlockstreamResearch/SPHINCS-Parameters (model/model.py), which this script imports.
Usage:  python3 shrincs_search.py /path/to/SPHINCS-Parameters [budget_factor]

What this script adds to that model ("how much C"):
  * FORS with z required zero bits in the message hash (FORS+C is the case z = a
    with one tree fewer), for any z;
  * PORS+FP with any authentication budget mmax (the repo ties mmax to a 1.11x rule),
    optionally with extra zero bits;
  * WOTS+C with zc chains forced to zero and left out of every layer.
BGS-CC sets are taken as the repository's search stored them, with its cover bits.
"""
import csv
import os
import sys
from math import ceil, comb, exp, expm1, fsum, lgamma, log, log1p, log2, sqrt

import numpy as np

def _find_repo():
    """Clone of BlockstreamResearch/SPHINCS-Parameters: first command-line argument if it is
    a directory, else $SPHINCS_PARAMETERS, else ./SPHINCS-Parameters next to this file."""
    here = os.path.dirname(os.path.abspath(__file__))
    cands = sys.argv[1:2] + [os.environ.get('SPHINCS_PARAMETERS', ''),
                             os.path.join(here, 'SPHINCS-Parameters')]
    for c in cands:
        if c and os.path.isfile(os.path.join(c, 'model', 'model.py')):
            return c
    sys.exit('SPHINCS-Parameters clone not found: pass its path as the first argument, set '
             'SPHINCS_PARAMETERS, or clone it next to this file (see README.md)')


def _budget_factor(default=2.0):
    try:
        return float(sys.argv[2])
    except (IndexError, ValueError):
        return default


REPO = _find_repo()
BUDGET_FACTOR = _budget_factor()
sys.path.insert(0, REPO + '/model')
import model as M                      # noqa: E402
from octopus_pmf import pmf_leftfilled  # noqa: E402  (model.py put third_party on the path)

N = 16
Q_LOG2 = 40
TARGET = 128.0
C_MSG = M.C_HMSG + M.C_PRFMSG          # one message-hash attempt: 7 compressions
LN2 = log(2)

BIP = dict(h=45, d=5, k=10, a=13, w=16)


# ---------------------------------------------------------------- security

def _log_pmf(h, r):
    """ln Pr[Bin(2^40, 2^-h) = r]."""
    q = 2**Q_LOG2
    # Factor q**r out of the binomial coefficient before taking logs.
    # Subtracting two lgamma values near lgamma(2**40) loses precision.
    log_product = fsum(log1p(-i / q) for i in range(r))
    return log_product + (Q_LOG2 - h) * r * LN2 - lgamma(r + 1) + (q - r) * log1p(-2.0**-h)


_PMF_CACHE = {}


def pmf_rows(h):
    """[(r, ln pmf(r))] for the r that matter, r >= 1."""
    if h not in _PMF_CACHE:
        lam = 2.0**(Q_LOG2 - h)
        lo = max(1, int(lam - 30 * sqrt(lam + 1) - 30))
        hi = int(lam + 30 * sqrt(lam + 1) + 30)
        q = 2**Q_LOG2
        log_no_hit = log1p(-2.0**-h)
        lp = _log_pmf(h, lo)
        rows = [(lo, lp)]
        # The exact adjacent probability ratio is (q-r)*p/((r+1)*(1-p)).
        for r in range(lo, hi):
            lp += log(lam / (r + 1)) + log1p(-r / q) - log_no_hit
            rows.append((r + 1, lp))
        _PMF_CACHE[h] = rows
    return _PMF_CACHE[h]


def _logsumexp(xs):
    m = max(xs)
    return m + log(sum(exp(x - m) for x in xs))


def ln_cov_fors(r, k, a):
    """ln (1 - (1 - 2^-a)^r)^k: every one of k trees has the needed leaf revealed."""
    return k * log(-expm1(r * log1p(-2.0**-a)))


def _ln_comb(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def ln_cov_pors(r, k, t):
    """ln C(min(rk, t), k) / C(t, k): k chosen leaves all among at most rk revealed."""
    m = min(r * k, t)
    if m < k:
        return float('-inf')
    if t < 2**40:
        return log(comb(m, k)) - log(comb(t, k))
    return _ln_comb(m, k) - _ln_comb(t, k)


def cover_bits(h, ln_cov):
    """-log2 of the per-attempt forgery probability, before any zero-bit rule."""
    terms = [lp + ln_cov(r) for r, lp in pmf_rows(h)]
    terms = [x for x in terms if x > float('-inf')]
    return -_logsumexp(terms) / LN2


# ---------------------------------------------------------------- hypertree

def _digit_strings(n, s, w):
    return M._digit_strings(n, s, w)


def wotsc_count(w, zc, s):
    """8n-bit digests whose first zc digits are 0 and whose other digits sum to s."""
    l1, pad = M.wots_len1(w), M.wots_pad_bits(w)
    if pad == 0:
        return _digit_strings(l1 - zc, s, w)
    return sum(_digit_strings(l1 - 1 - zc, s - last, w) for last in range(0, w, 2**pad))


_SWN_CACHE = {}


def wotsc_target(w, zc):
    """Target digit sum: the repo's S_wn for zc = 0, otherwise the most likely sum."""
    if zc == 0 and w in M.SWN:
        return M.SWN[w]
    key = (w, zc)
    if key not in _SWN_CACHE:
        l = M.wots_len1(w) - zc
        mid = l * (w - 1) // 2
        _SWN_CACHE[key] = max(range(max(0, mid - w), mid + w + 1),
                              key=lambda s: (wotsc_count(w, zc, s), s))
    return _SWN_CACHE[key]


def hypertree(h, d, w, zc=None):
    """Size (with R), signing and verification compressions of the hypertree,
    without the message hash. zc None: WOTS-TW. zc >= 0: WOTS+C with zc zero chains."""
    hp = h // d
    if zc is None:
        m = M.hypertree_metrics(h, d, w, 0)
        return m['size'], m['sg'] - C_MSG, m['sv'] - M.C_HMSG
    l = M.wots_len1(w) - zc
    s = wotsc_target(w, zc)
    attempts = -(-2**(8 * N) // wotsc_count(w, zc, s))
    thl = M.compute_th(l)
    merkle = 2**hp * (l * M.C_PRF + l * (w - 1) * M.C_TH1 + thl) + (2**hp - 1) * M.C_TH2
    verify = ((w - 1) * l - s) * M.C_TH1 + M.C_TH1C + thl
    size = d * (hp * N + l * N + M.C_SIZE) + M.R_SIZE
    sg = d * merkle + d * attempts * M.C_TH1C - verify - hp * M.C_TH2
    sv = d * verify + h * M.C_TH2
    return size, sg, sv


# ---------------------------------------------------------------- few-time keys

def fors_options(h, budget, kmax=40, amax=24, zmax=26):
    out = []
    for a in range(3, amax + 1):
        build1 = 2 * 2**a + (2**a - 1)
        for k in range(1, kmax + 1):
            build = k * build1 + M.compute_th(k)
            if build > budget:
                break
            bits = cover_bits(h, lambda r: ln_cov_fors(r, k, a))
            z = max(0, ceil(TARGET - bits - 1e-9))
            if z > zmax:
                continue
            sg = build + C_MSG * 2**z
            if sg > budget:
                continue
            out.append((N * k * (a + 1), sg, k + k * a + M.compute_th(k),
                        ('FORS', k, a, z, round(bits + z, 3))))
            if z == 0:
                break                      # more trees only add size
    return out


_OCT_CACHE = {}


def octopus_cdf(t, k):
    """[(mmax, Pr[m <= mmax], E[m | m <= mmax])] for k random leaves of a t-leaf tree."""
    key = (t, k)
    if key not in _OCT_CACHE:
        pmf = pmf_leftfilled(t, k)
        rows, run, runm = [], 0.0, 0.0
        for m in range(max(pmf) + 1):
            p = pmf.get(m, 0.0)
            run += p
            runm += p * m
            if run > 0:
                rows.append((m, run, runm / run))
        _OCT_CACHE[key] = rows
    return _OCT_CACHE[key]


def pors_options(h, budget, ks, a_range, zmax=26):
    out = []
    for a in a_range:
        for k in ks:
            t = k * 2**a
            sub = t.bit_length() - 1
            build = 2 * t + (2**sub - 1) + (t - 2**sub)
            if build > budget:
                continue
            bits = cover_bits(h, lambda r: ln_cov_pors(r, k, t))
            z = max(0, ceil(TARGET - bits - 1e-9))
            if z > zmax:
                continue
            for mmax, p, mavg in octopus_cdf(t, k):
                sg = build + C_MSG * 2**z / p
                if sg > budget:
                    continue
                out.append((N * (k + mmax), sg, k + mmax,
                            ('PORS+FP', k, a, z, mmax, round(bits + z, 3),
                             round(log2(1 / p) + z, 2), round(N * (k + mavg), 1))))
                if p > 0.999:
                    break
    return out


def bgs_options(budget):
    """h -> options, from the sets the repository's search kept at 2^40."""
    by_h = {}
    with open(REPO + '/bgs_cc/q40_sets.csv', newline='') as fh:
        for row in csv.DictReader(fh):
            if float(row['cover_bits']) < TARGET:
                continue
            h = int(row['h'])
            c = [int(x) for x in row['c'].split()]
            args = (h, int(row['K']), int(row['L']), int(row['r']), int(row['b']),
                    int(row['u']), c, int(row['E']), int(row['delta']))
            m = M.bgs_fts_metrics(*args)
            sg = m['sg'] + C_MSG
            if sg > budget:
                continue
            by_h.setdefault(h, []).append((m['size'], sg, m['sv'], ('BGS-CC',) + args[1:] +
                                           (float(row['cover_bits']),)))
    return by_h


# ---------------------------------------------------------------- search

def best_pair(ht_opts, fts_opts, budget, sv_cap=None):
    """Smallest ht + fts with signing within budget (and verification within sv_cap)."""
    if not ht_opts or not fts_opts:
        return None
    hs = np.array([o[0] for o in ht_opts]); hg = np.array([o[1] for o in ht_opts], float)
    hv = np.array([o[2] for o in ht_opts])
    fs = np.array([o[0] for o in fts_opts]); fg = np.array([o[1] for o in fts_opts], float)
    fv = np.array([o[2] for o in fts_opts])
    best = None
    for i in range(len(ht_opts)):
        ok = hg[i] + fg <= budget
        if sv_cap is not None:
            ok &= M.C_HMSG + hv[i] + fv <= sv_cap
        if not ok.any():
            continue
        # smallest size, then cheapest signing
        cand = np.where(ok, fs * 1e9 + fg, np.inf)
        j = int(cand.argmin())
        tot = (int(hs[i] + fs[j]) + M.IND_SIZE, float(hg[i] + fg[j]),
               int(M.C_HMSG + hv[i] + fv[j]), ht_opts[i][3], fts_opts[j][3])
        if best is None or tot[:2] < best[:2]:
            best = tot
    return best


def main(fixed_tree=None):
    """fixed_tree (h, d, w): keep that hypertree shape and search only the rest."""
    base = M.spx_metrics(**BIP)
    base_bits = cover_bits(BIP['h'], lambda r: ln_cov_fors(r, BIP['k'], BIP['a']))
    budget = BUDGET_FACTOR * base['sg']
    print(f"BIP draft stateless: size {base['size'] + 1} B, sign {base['sg']:,} C, "
          f"verify {base['sv']:,} C, security {base_bits:.2f} bits")
    print(f"signing budget ({BUDGET_FACTOR}x): {budget:,.0f} C\n")

    ws_tw = [4, 16, 32, 64, 128, 256]
    ws_wc = [4, 16, 32, 64, 128, 256]
    bgs = bgs_options(budget)
    results = {}
    if fixed_tree:
        ws_tw = ws_wc = [fixed_tree[2]]
    for h in ([fixed_tree[0]] if fixed_tree else range(24, 73)):
        ht = {'TW': [], 'WC0': [], 'WC': []}
        for d in ([fixed_tree[1]] if fixed_tree else range(1, 26)):
            if h % d or h // d > 24:
                continue
            for w in ws_tw:
                s, g, v = hypertree(h, d, w)
                if g <= budget:
                    ht['TW'].append((s, g, v, ('WOTS-TW', h, d, w)))
            for w in ws_wc:
                for zc in range(0, 9):
                    if zc >= M.wots_len1(w) - 2:
                        break
                    s, g, v = hypertree(h, d, w, zc)
                    if g > budget:
                        continue  # omitting another chain can lower the tree build cost
                    opt = (s, g, v, ('WOTS+C', h, d, w, zc))
                    ht['WC'].append(opt)
                    if zc == 0:
                        ht['WC0'].append(opt)
        if not ht['TW'] and not ht['WC']:
            continue
        fors = fors_options(h, budget)
        fors0 = [o for o in fors if o[3][3] == 0]
        pors = pors_options(h, budget, ks=range(4, 33), a_range=range(3, 19))
        fams = {
            '1 WOTS-TW + FORS (SLH-DSA components, re-tuned)': (ht['TW'], fors0),
            '2 WOTS+C + FORS': (ht['WC0'], fors0),
            '3 WOTS+C + FORS, zero bits': (ht['WC0'], fors),
            '4 WOTS+C zero chains + FORS, zero bits': (ht['WC'], fors),
            '5 WOTS+C zero chains + PORS+FP': (ht['WC'], pors),
            '6 WOTS+C zero chains + BGS-CC': (ht['WC'], bgs.get(h, [])),
        }
        for name, (a_, b_) in fams.items():
            for cap_name, cap in (('any verify', None), ('verify <= BIP', base['sv'])):
                r = best_pair(a_, b_, budget, cap)
                if r and ((name, cap_name) not in results or r[:2] < results[name, cap_name][:2]):
                    results[name, cap_name] = r
        print(f"h={h} done", file=sys.stderr, flush=True)

    for cap_name in ('any verify', 'verify <= BIP'):
        print(f"=== {cap_name} ===")
        for (name, cn), r in sorted(results.items()):
            if cn != cap_name:
                continue
            print(f"{name}\n   size {r[0]} B  sign {r[1]:,.0f} C ({r[1] / base['sg']:.2f}x)  "
                  f"verify {r[2]:,} C\n   hypertree {r[3]}\n   bottom key {r[4]}")
        print()


if __name__ == '__main__':
    main(tuple(int(x) for x in sys.argv[3].split(',')) if len(sys.argv) > 3 else None)
