"""Direct aggregation of the 1x ring model; no external SPHINCS checkout needed."""
import argparse
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ring_exact import RingExact
from coverage_average import poisson_average


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--nmax', type=int, choices=(2, 3), default=2)
    parser.add_argument('--qmax', type=int, default=80)
    args = parser.parse_args()
    if args.qmax < 8 or args.qmax > 152:
        parser.error('qmax must be 8..152 (q/m <= 0.15 for this model)')
    model = RingExact(1019, 6, 5, 12, nmax=args.nmax, shared=True)
    result = poisson_average(lambda q: model.coverage(q, {9})[9], 8, args.qmax)
    print(json.dumps(dict(nmax=args.nmax, qmax=args.qmax,
                         partial_probability=result.partial_probability,
                         tail_bound=result.tail_bound,
                         bits_lower=result.bits_lower, bits_upper=result.bits_upper), indent=2))

if __name__ == '__main__':
    main()
