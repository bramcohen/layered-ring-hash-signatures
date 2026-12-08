#!/usr/bin/env python3
"""Whole-signature model of the leading shrincspl.us design, to see what a different few-time
signature does to the final size once everything else is re-tuned around it.

The model follows the 2,812-byte entry (Layr-Labs/shrincs.golf 69c7e71) as dissected in
LEADER2.md, with the constants of the 2,810-byte entry (33e6976): a 4-layer hypertree (heights 10, 10, 9, 9) of target-sum Winternitz layers with a
counter and a carried authentication node per layer, a message-hash gate that carries the top
authentication node, node values in sets of size HI * 2^120 (Merkle) and HI * 2^121 (chain),
and the budget rules of the competition.  Every formula below is checked against that entry's
own numbers in `calibrate()`.

It is a model of sizes and budgets, not of proofs: it assumes the proof obligations can be met
for whatever few-time signature is plugged in.
"""
from functools import lru_cache
from math import ceil, comb, exp, floor, lgamma, log, log2

SIGN_BUDGET, KEYGEN_BUDGET = 3_744_996, 395_263
SIGN_PROOF_SLACK = 1_500            # margin kept below the budget (the 2,810-byte entry is within about 1,850)
LAM = SIGN_BUDGET / (16 * log(2))   # 337,680: scale of the exponential-moment rule
HEIGHTS = (10, 10, 9, 9)
LIFETIME = 2**40 + 2**32 + 2**22    # signed digests plus early-hit digests (the 2,810-byte entry's cap)
SECURITY_LIMIT = 0.9994              # the leader's total is 0.99925 plus small terms
SURVIVE = 198_640_652_983 / (960 * 960 * 512 * 422)   # usable share of positions (M_PR / HT_INST)
STEP1_PER_LAYER = 2                 # the 2,810-byte entry reserves two first-step slots per Winternitz layer


@lru_cache(maxsize=None)
def n_words(L, W, V):
    """Digit vectors of length L with digits 0..W-1 and sum V."""
    return sum((-1)**j * comb(L, j) * comb(V - j * W + L - 1, L - 1) for j in range(V // W + 1))


def loop_equiv(tries, cost=1):
    """Moment-equivalent compressions of a retry loop with `tries` expected tries."""
    x = cost * tries / LAM
    return float('inf') if x >= 1 else -LAM * log(1 - x)


def leaf_cost(L, W):
    words = 2 + 2 * L                       # header, tree, then two words per chain end
    return 2 + L * (W - 1) + ceil(words / 8)


class Fts:
    def __init__(self, name, chain_values, merkle_values, step1_values, build, verify, coverage_units):
        """coverage_units(positions, gate) -> units of 2^-127 per query that coverage costs."""
        self.name, self.chain, self.merkle, self.step1 = name, chain_values, merkle_values, step1_values
        self.build, self.verify, self.coverage_units = build, verify, coverage_units


def evaluate(fts, layers, leaves, hi_a, gate, salt_bits, verbose=False, why=None):
    """layers: 4 tuples (L, W, V, T): chains, radix, target sum, carry divisor.
    leaves: real leaves per tree, bottom layer first.  Returns a dict, or None if infeasible."""
    node = hi_a * 2**120
    hi_1 = ceil(1 / (2 / hi_a - 2**-7))                        # 2^-128 + 1/M_1 <= 1/M_a
    # Winternitz message space must cover a node pair's digest: words * carry >= node set
    for (L, W, V, T) in layers:
        if n_words(L, W, V) * T < node:
            if why is not None: why.append('words')
            return None
    positions = 1
    for n in leaves:
        positions *= n
    # ---- security, units of 2^-127 per query
    c_units = 128.0 / hi_a
    cov = fts.coverage_units(positions * SURVIVE, gate, salt_bits)
    if c_units + cov > SECURITY_LIMIT:
        if why is not None: why.append('security')
        return None
    # ---- signing
    lc = [leaf_cost(L, W) for (L, W, V, T) in layers]
    top = leaves[3] * lc[3] + (2**HEIGHTS[3] - leaves[3]) * 7 + 2**HEIGHTS[3] - 1
    if top + 1 > KEYGEN_BUDGET:
        if why is not None: why.append('keygen')
        return None
    det = top + 1 + fts.build
    for l in range(3):
        det += leaves[l] * lc[l] + (2**HEIGHTS[l] - leaves[l]) * 7 + 2**HEIGHTS[l] - 2
    L3, W3, V3, T3 = layers[3]
    det += 2 + L3 * (W3 - 1) - V3
    grind = loop_equiv(gate) + sum(loop_equiv(T) for (L, W, V, T) in layers)
    sign = det + grind
    if sign > SIGN_BUDGET - SIGN_PROOF_SLACK:
        if why is not None: why.append('sign')
        return None
    # ---- size in bits
    n_chain = fts.chain + sum(L for (L, W, V, T) in layers)
    n_step1 = fts.step1 + 4 * STEP1_PER_LAYER
    n_chain -= 4 * STEP1_PER_LAYER
    n_merkle = fts.merkle + sum(HEIGHTS) - 5                    # five authentication nodes are carried
    bits = n_chain * (121 + log2(hi_a)) + n_step1 * (121 + log2(hi_1)) + n_merkle * (120 + log2(hi_a))
    carried = 4 * (120 + log2(hi_a)) - sum(log2(T) for (L, W, V, T) in layers) + (120 + log2(hi_a)) - log2(gate)
    counters = sum(log2(17.33 * T) for (L, W, V, T) in layers[:3]) + log2(62.39 * layers[3][3])
    bits += carried + counters + salt_bits
    size = ceil(bits / 8)
    # ---- verification
    climb = [HEIGHTS[0] - 1, HEIGHTS[1] - 1, HEIGHTS[2] - 1, HEIGHTS[3]]
    ver = 1 + fts.verify + sum(1 + V + ceil((2 + 2 * L) / 8) + climb[l] for l, (L, W, V, T) in enumerate(layers))
    if 5024 * ver > 4121 * size:
        if why is not None: why.append('verify')
        return None
    out = dict(size=size, bits=bits, verify=ver, verify_limit=4121 * size // 5024, sign=sign, det=det,
               grind=grind, keygen=top + 1, positions=log2(positions), load=LIFETIME / (positions * SURVIVE),
               c_units=c_units, coverage_units=cov, hi_1=hi_1)
    if verbose:
        print({k: (round(v, 3) if isinstance(v, float) else v) for k, v in out.items()})
    return out


def poisson_mean(bits_by_q, load, tail_bits):
    """Mean coverage 2^-x from a table q -> bits; loads beyond the table charged at 2^-tail_bits."""
    tot, qmax = 0.0, max(bits_by_q)
    for q in range(1, 400):
        p = exp(-load + q * log(load) - lgamma(q + 1))
        tot += p * 2.0**-(bits_by_q[q] if q <= qmax else tail_bits)
    return tot


def bgs_leader():
    # coverage as certified at HEAD: second-moment term plus high-load term, fixed
    return Fts('leader BGS', 46, 4, 1, 561_246, 501, lambda pos, gate, salt: 0.0797 + 0.0046)


def ring_fts(name, plain, chained, build, verify, bits_by_q, tail_bits):
    def cov(pos, gate, salt):
        load = LIFETIME / pos
        mu = poisson_mean(bits_by_q, load, tail_bits)
        first = mu * 2.0**127 / gate
        m2 = mu * mu + mu / pos                                # generic second moment (VarDecomp)
        early = 2 * (m2 * (2.0**-(salt - 1) / 2**16 + 2.0**(-2 * (salt - 1))))**0.5 * 2.0**127
        return first + early
    return Fts(name, chained, plain, 0, build, verify, cov)


LEADER_LAYERS = ((22, 43, 404, 51_569), (22, 43, 404, 51_569), (20, 65, 527, 52_879), (22, 43, 404, 51_569))
LEADER_LEAVES = (960, 960, 512, 422)


def calibrate():
    r = evaluate(bgs_leader(), LEADER_LAYERS, LEADER_LEAVES, 140, 93_300, 96, verbose=True, why=[])
    print('leader: model size', r['size'], '(actual 2810); verify', r['verify'], '(actual 2304); sign',
          round(r['sign']), '(actual about 3,743,147); keygen', r['keygen'], '(actual 394,445)')


if __name__ == '__main__':
    calibrate()


# ---------------------------------------------------------------- re-tuning around an FTS

def layer_menu(L, hi_a, widths=range(34, 76), carries=tuple(int(2**(14 + i / 3)) for i in range(10)) + (51_569, 52_879)):
    """Options (W, V, T) for a layer of L chains: for each radix and carry divisor, the smallest
    target sum whose word count times the divisor covers the node set."""
    node = hi_a * 2**120
    out = []
    for W in widths:
        top = L * (W - 1) // 2
        if n_words(L, W, top) * carries[-1] < node:
            continue
        for T in carries:
            lo, hi = 0, top
            if n_words(L, W, hi) * T < node:
                continue
            while lo < hi:
                mid = (lo + hi) // 2
                if n_words(L, W, mid) * T >= node:
                    hi = mid
                else:
                    lo = mid + 1
            out.append((W, lo, T))
    return out


def _pareto(menu, n, L, top_layer):
    """Options not beaten on both signing cost and target sum."""
    pts = []
    for (W, V, T) in menu:
        build = (2 if top_layer else 1) * n * leaf_cost(L, W) + loop_equiv(T)
        pts.append((build, V, W, T))
    pts.sort()
    out, best_v = [], None
    for build, V, W, T in pts:
        if best_v is None or V < best_v:
            out.append((W, V, T)); best_v = V
    return out


def optimize(fts, leaves=LEADER_LEAVES, gate=93_300, salts=(96,), Ls=None, verbose=True):
    """Smallest size found with the few-time signature `fts`, re-tuning the Winternitz layers:
    every combination of undominated (radix, target sum, carry) options, layers 0 and 1 alike."""
    best = None
    Ls = Ls or [(a, a, b, c) for a in (20, 21, 22) for b in (19, 20, 21) for c in (20, 21, 22)]
    pos = 1
    for n in leaves:
        pos *= n
    for salt in salts:
        cov = fts.coverage_units(pos * SURVIVE, gate, salt)
        if cov >= SECURITY_LIMIT:
            continue
        hi = ceil(128.0 / (SECURITY_LIMIT - cov))               # smallest node radix the coverage allows
        menus = {}
        for Lv in sorted(Ls, key=sum):
            if best is not None and sum(Lv) > best[4] and salt == best[3]:
                continue                                        # more chains cannot be smaller
            for l, L in enumerate(Lv):
                if (L, l) not in menus:
                    menus[(L, l)] = _pareto(layer_menu(L, hi), leaves[l], L, l == 3)
            m0, m2, m3 = menus[(Lv[0], 0)], menus[(Lv[2], 2)], menus[(Lv[3], 3)]
            for o0 in m0:
                for o2 in m2:
                    for o3 in m3:
                        layers = ((Lv[0],) + o0, (Lv[1],) + o0, (Lv[2],) + o2, (Lv[3],) + o3)
                        r = evaluate(fts, layers, leaves, hi, gate, salt)
                        if r and (best is None or (r['bits'], r['sign']) < (best[0]['bits'], best[0]['sign'])):
                            best = (r, layers, hi, salt, sum(Lv))
    if verbose and best:
        r, layers, hi, salt, _ = best
        print(f"{fts.name}: {r['size']} bytes ({r['bits']:.1f} bits)  radix {hi}  salt {salt}  layers {layers}")
        print(f"     verify {r['verify']}/{r['verify_limit']}  sign {r['sign']:,.0f}/{SIGN_BUDGET - SIGN_PROOF_SLACK:,}  "
              f"coverage {r['coverage_units']:.3f} + node {r['c_units']:.3f} units  load {r['load']:.2f}")
    elif verbose:
        print(f'{fts.name}: nothing feasible')
    return best


_MENU_CACHE = {}


def fast_optimize(fts, leaves=LEADER_LEAVES, gates=(93_300,), salts=(96,), Ls=None):
    """As optimize, much faster.  For fixed chain counts, node radix, gate and salt the size
    does not depend on the radix, target sum or carry divisor of a layer (the carried bits and
    the counter bits cancel), so only feasibility has to be searched: the cheapest signing cost
    whose target sums fit the verification limit.  Returns (result, layers, radix, salt, gate)."""
    Ls = Ls or [(a, a, b, c) for a in (20, 21, 22) for b in (19, 20, 21) for c in (20, 21, 22)]
    pos = 1
    for n in leaves:
        pos *= n
    best = None
    for salt in salts:
        for gate in gates:
            cov = fts.coverage_units(pos * SURVIVE, gate, salt)
            if cov >= SECURITY_LIMIT:
                continue
            hi = ceil(128.0 / (SECURITY_LIMIT - cov))
            if hi >= 240:                                   # no first-step radix can make up for a node set this large
                continue
            for Lv in sorted(Ls, key=sum):
                menus = []
                for l, L in enumerate(Lv):
                    key = (L, hi, leaves[l], l == 3)
                    if key not in _MENU_CACHE:
                        opts = _pareto(layer_menu(L, hi), leaves[l], L, l == 3)
                        # (signing cost of the layer, target sum, option), cheapest first
                        _MENU_CACHE[key] = sorted(((2 if l == 3 else 1) * leaves[l] * leaf_cost(L, o[0]) + loop_equiv(o[2]), o[1], o)
                                                  for o in opts)
                    menus.append(_MENU_CACHE[key])
                if not all(menus):
                    continue
                probe = tuple((L,) + m[0][2] for L, m in zip(Lv, menus))
                # size and limits do not depend on the options: read them off any combination
                node = hi * 2**120
                n_chain = fts.chain + sum(Lv) - 4 * STEP1_PER_LAYER
                hi_1 = ceil(1 / (2 / hi - 2**-7))
                bits = (n_chain * (121 + log2(hi)) + (fts.step1 + 4 * STEP1_PER_LAYER) * (121 + log2(hi_1))
                        + (fts.merkle + sum(HEIGHTS) - 5) * (120 + log2(hi)) + 5 * (120 + log2(hi)) - log2(gate)
                        + 3 * log2(17.33) + log2(62.39) + salt)
                if best is not None and bits >= best[0]['bits']:
                    continue
                size = ceil(bits / 8)
                climb = [HEIGHTS[0] - 1, HEIGHTS[1] - 1, HEIGHTS[2] - 1, HEIGHTS[3]]
                vmax = 4121 * size // 5024 - 1 - fts.verify - sum(1 + ceil((2 + 2 * L) / 8) + climb[l] for l, L in enumerate(Lv))
                found = None
                m0, m2, m3 = menus[0], menus[2], menus[3]
                # layer 3 options by target sum, with the cheapest signing cost at or below it
                by_v = sorted(m3, key=lambda x: x[1])
                pref, cur = [], None
                for x in by_v:
                    if cur is None or x[0] < cur[0]:
                        cur = x
                    pref.append((x[1], cur))
                import bisect
                vs = [p[0] for p in pref]
                for c0, v0, o0 in m0:
                    for c2, v2, o2 in m2:
                        rest = vmax - 2 * v0 - v2
                        i = bisect.bisect_right(vs, rest) - 1
                        if i < 0:
                            continue
                        c3, v3, o3 = pref[i][1]
                        tot = 2 * c0 + c2 + c3
                        if found is None or tot < found[0]:
                            found = (tot, o0, o2, o3)
                if found is None:
                    continue
                layers = ((Lv[0],) + found[1], (Lv[1],) + found[1], (Lv[2],) + found[2], (Lv[3],) + found[3])
                r = evaluate(fts, layers, leaves, hi, gate, salt)
                if r and (best is None or r['bits'] < best[0]['bits']):
                    best = (r, layers, hi, salt, gate)
    return best
