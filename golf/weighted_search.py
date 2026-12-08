#!/usr/bin/env python3
"""Optimise product-form pattern weights for rings that just miss the leader's coverage.

Candidates come from the cached scan of ring_vs_leader.py: rings with 50 to 52 values that fit
the leader's few-time budgets (for 0 or 1 halvings of a bottom tree) under uniform patterns.
For each, the weights phi are tuned by Nelder-Mead to maximise the load-averaged security.
One process; a few hundred megabytes.
"""
import os, sys, pickle, time
from math import log2, sqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from weighted import RingExactW, avg_bits
import ring_vs_leader as RL

NEED = RL.LEADER['bits']


def tune(m, D, c, g, E, lam, iters=60):
    def f(x):
        phi = np.exp(np.concatenate([[0.0], x, [0.0]]))      # phi(0) = phi(c) = 1 fixes scale and tilt
        return -avg_bits(RingExactW(m, c, g, E, phi), m, D, lam)
    x0 = np.zeros(c - 1)
    base = -f(x0)
    simplex = np.vstack([x0] + [x0 + 0.6 * np.eye(c - 1)[i] for i in range(c - 1)])
    r = minimize(f, x0, method='Nelder-Mead',
                 options=dict(maxfev=iters * (c - 1), xatol=0.02, fatol=0.003, initial_simplex=simplex))
    phi = np.exp(np.concatenate([[0.0], r.x, [0.0]]))
    return base, -r.fun, phi


if __name__ == '__main__':
    res = pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ring_scan_cache_n2.pkl'), 'rb'))
    out = []
    for t_, saved in RL.HALVINGS[:2]:
        lam = RL.LAM * 2**t_
        P = RL.pmf(lam)
        for K in (52, 51, 50):
            dS = 15.9 * t_ + 16.0 * (RL.LEADER['values'] - K)
            cands = []
            for r in res:
                if r[0] != K or r[1] > RL.LEADER['sign'] + saved or r[2] > RL.LEADER['verify'] - t_ - 0.8203 * dS:
                    continue
                if (lam + 4 * sqrt(lam)) / r[4] > 0.15:
                    continue
                bits = -log2(float((P * 2.0**r[3].astype(np.float64)).sum()))
                cands.append((bits, r))
            cands.sort(key=lambda x: -x[0])
            print(f'{t_} halvings, {K} values (size {2824 - dS:.0f}): best uniform {cands[0][0]:.2f} bits, need {NEED}'
                  if cands else f'{t_} halvings, {K} values: no ring fits the budgets', flush=True)
            for bits, r in cands[:int(os.environ.get('TOP', '3'))]:
                K_, build, verify, lc, m, D, c, g, E, N = r
                t0 = time.time()
                base, best, phi = tune(m, D, c, g, E, lam)
                X = RingExactW(m, c, g, E, phi)
                ent, col = X.pattern_bits() if (c + 1)**g <= 3e6 else (float('nan'), float('nan'))
                print(f'   m={m} D={D} c={c} g={g} E={E} sign {build:,} verify {verify}: uniform {base:.2f} -> weighted {best:.2f} '
                      f'({best - base:+.2f})  phi={np.round(phi, 3).tolist()}  pattern entropy {ent:.2f}, uniform {log2(N):.2f} '
                      f'({time.time() - t0:.0f}s)', flush=True)
