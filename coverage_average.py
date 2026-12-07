"""Direct Poisson averaging, without interpolation between signature counts.

The geometric bound controls only the omitted Poisson tail, assuming coverage
is in [0,1]. It does NOT bound errors in the supplied coverage model. All
calculations use ordinary floating point, not certified interval arithmetic.
"""
from math import exp, fsum, isfinite, lgamma, log, log2
from typing import NamedTuple


class Average(NamedTuple):
    partial_probability: float
    tail_bound: float

    @property
    def probability_upper(self):
        return min(1.0, self.partial_probability + self.tail_bound)

    @property
    def bits_lower(self):
        p = self.probability_upper
        return -log2(p) if p else float('inf')

    @property
    def bits_upper(self):
        p = self.partial_probability
        return -log2(p) if p else float('inf')


def poisson_average(coverage, mean, qmax):
    """Evaluate coverage(q) for every integer q in [0,qmax].

    qmax must be >= mean. For q>qmax, successive Poisson masses have
    ratio <= mean/(qmax+2), so the entire tail is bounded by a geometric
    series starting at P(N=qmax+1). Choose qmax so that this bound is small
    relative to the reported probability; otherwise the interval is wide.
    A zero mean evaluates only coverage(0).
    """
    if not isfinite(mean) or mean < 0:
        raise ValueError('mean must be finite and nonnegative')
    if isinstance(qmax, bool) or not isinstance(qmax, int) or qmax < mean:
        raise ValueError('qmax must be an integer >= mean')

    def checked(q):
        value = float(coverage(q))
        if not isfinite(value) or not 0 <= value <= 1:
            raise ValueError('coverage(%d) must be finite and in [0,1]' % q)
        return value

    if mean == 0:
        return Average(checked(0), 0.0)
    log_mean = log(mean)
    terms = [exp(-mean + q * log_mean - lgamma(q + 1)) * checked(q)
             for q in range(qmax + 1)]
    first = exp(-mean + (qmax + 1) * log_mean - lgamma(qmax + 2))
    tail = first / (1 - mean / (qmax + 2))
    return Average(min(1.0, fsum(terms)), min(1.0, tail))
