#!/usr/bin/env python3
"""Three-tracked count (the best estimate of the truth) for the size search's finalists."""
import os, sys
from math import log2
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import treetop
from ring_exact import RingExact
for (m, k, i0, D, c, g, E) in ((1693, 10, 4, 37, 8, 4, 11), (2053, 11, 5, 38, 6, 5, 12), (1907, 10, 4, 38, 7, 5, 14)):
    for n in (2, 3):
        X = RingExact(3, c, g, E, nmax=n, shared=True)
        print(f'm={m} plain {i0} ring layers {D} c={c} g={g} E={E}, {n} tracked: ' +
              ' '.join(f'{q}:{-log2(treetop.coverage(X, q, m, k, i0, D)):.2f}' for q in (1, 2, 3, 4, 6, 8, 12, 16, 20, 24)), flush=True)
        del X
