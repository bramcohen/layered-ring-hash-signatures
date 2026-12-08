#!/usr/bin/env python3
"""The resource rules of the shrincspl.us competition (github.com/Layr-Labs/shrincs.golf,
RULES.md and ShrincsGolf/Parameters.lean), as plain functions.

Costs are compressions: a HASH call on 64 k bytes costs k.  Signature bytes S rank first.
  keygen, sign:  E[2^(16 N / BUDGET)] <= 2^16 over the oracle and a uniform message
  verify:        5024 N <= 4121 S for every input, and cycles <= 200 S
  security:      Pr[forgery] <= Q / 2^127 with Q hash calls and at most 2^40 signing requests
"""
from math import log2

BUDGET_KEYGEN = 395_263
BUDGET_SIGN = 3_744_996
TAIL = 16                      # lambda
VERIFY_NUM, VERIFY_DEN = 4121, 5024
CYCLES_PER_BYTE = 200
CYCLES_PER_COMPRESSION = 130
SECURITY_BITS = 127
LIFETIME_LOG2 = 40
MESSAGE_BYTES, SECRET_BYTES, PUBLIC_BYTES = 32, 32, 16


def verify_cap(S):
    """Most compressions a verification of an S-byte signature may use."""
    return VERIFY_NUM * S // VERIFY_DEN


def log2_tail(det, grinds, budget):
    """log2 of E[2^(16 N / budget)] for N = det + sum of grinding stages.

    grinds: [(p, cost)] independent stages; a stage tries until success, each try costing
    `cost` compressions and succeeding with probability p.  Returns +inf if the moment
    diverges.  The rule requires the result to be at most 16."""
    total = TAIL * det / budget
    for p, cost in grinds:
        x = 2.0 ** (TAIL * cost / budget)
        if (1 - p) * x >= 1:
            return float('inf')
        total += log2(p * x / (1 - (1 - p) * x))
    return total


def sign_ok(det, grinds):
    return log2_tail(det, grinds, BUDGET_SIGN) <= TAIL


def keygen_ok(det, grinds=()):
    return log2_tail(det, grinds, BUDGET_KEYGEN) <= TAIL


def sign_headroom(det, grinds):
    """Deterministic compressions that could still be added before the signing rule fails."""
    used = log2_tail(det, grinds, BUDGET_SIGN)
    return (TAIL - used) * BUDGET_SIGN / TAIL if used < float('inf') else float('-inf')


if __name__ == '__main__':
    print('verification cap at 2824 bytes:', verify_cap(2824))
    # a stage with expected 2^15 tries of 1 compression each
    for bits in (10, 15, 17, 18):
        p = 2.0 ** -bits
        print(f'grinding 2^{bits} tries x 1 compression: costs {BUDGET_SIGN - sign_headroom(0, [(p, 1)]):,.0f} '
              f'of the signing budget (mean {2**bits:,})')
