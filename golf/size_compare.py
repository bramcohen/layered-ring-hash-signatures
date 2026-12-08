#!/usr/bin/env python3
"""Final size with the leader's few-time signature and with ring variants, everything else
re-tuned by size_model.optimize.  Output in ../results/golf_size_compare.txt."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from size_model import *
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')


def load(f):
    b = {}
    for line in open(os.path.join(R, f)):
        m = re.search(r'q=\s*(\d+)\s+bound\s+([\d.]+)', line)
        if m:
            b[int(m.group(1))] = float(m.group(2))
    return b


CASES = (('ring 50 values, 6/5/12, lighter bound', 'golf_treetop_light_6_5_12.txt', 0.0, 429, 477_895),
         ('ring 50 values, 6/5/12 with tree block 9/18, lighter bound', 'golf_treetop_light_6_5_12_tree9_18.txt', 0.0, 450, 483_943),
         ('ring 50 values, 7/5/14, lighter bound', 'golf_treetop_light_7_5_14.txt', 0.0, 491, 545_906),
         ('ring 50 values, 2083 5/5/10, lighter bound', 'golf_treetop_light_2083_5_5_10.txt', 0.0, 367, 501_324),
         ('ring 50 values, 6/5/12, if the bound equalled the best estimate of the truth (+1.5 bits)', 'golf_treetop_light_6_5_12.txt', 1.5, 429, 477_895),
         ('ring 50 values, 7/5/14, if the bound equalled the best estimate of the truth (+1.5 bits)', 'golf_treetop_light_7_5_14.txt', 1.5, 491, 545_906))

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'leader'):
        calibrate()
        optimize(bgs_leader())
    for i, (name, f, shift, ver, build) in enumerate(CASES):
        if which in ('all', str(i)):
            b = load(f)
            qm = max(b)
            bb = {q: v + shift for q, v in b.items()}
            best = None
            for gate in (93_300, 120_000, 150_000, 186_600, 220_000, 250_000):
                r = optimize(ring_fts(name + f' (curve to {qm} signatures)', 5, 45, build, ver, bb, bb[qm] - 12),
                             gate=gate, salts=(96, 100, 104), verbose=False)
                if r and (best is None or r[0]['bits'] < best[0][0]['bits']):
                    best = (r, gate)
            if best is None:
                print(name, ': nothing feasible')
            else:
                (r, layers, hi, salt, _), gate = best
                print(f"{name} (curve to {qm} signatures): {r['size']} bytes ({r['bits']:.1f} bits)  gate 1/{gate:,}  radix {hi}  salt {salt}  layers {layers}")
                print(f"     verify {r['verify']}/{r['verify_limit']}  sign {r['sign']:,.0f}/{SIGN_BUDGET - SIGN_PROOF_SLACK:,}  "
                      f"coverage {r['coverage_units']:.3f} + node {r['c_units']:.3f} units  load {r['load']:.2f}", flush=True)
