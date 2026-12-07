import math
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coverage_average import poisson_average


class Averaging(unittest.TestCase):
    def test_known_poisson_identity(self):
        # E[2^-N] = exp(-mean/2), not a signature-security assertion.
        for mean, cutoff in [(0.1, 4), (8, 40), (128, 260)]:
            result = poisson_average(lambda q: 2.0**-q, mean, cutoff)
            exact = math.exp(-mean / 2)
            self.assertLessEqual(result.partial_probability, exact * (1+1e-12))
            self.assertGreaterEqual(result.probability_upper, exact * (1-1e-12))

    def test_visits_every_integer_and_zero(self):
        seen = []
        def covered(q):
            seen.append(q)
            return float(q == 1)
        r = poisson_average(covered, 8, 80)
        self.assertEqual(seen, list(range(81)))
        self.assertAlmostEqual(r.partial_probability, 8*math.exp(-8), places=15)
        self.assertLess(r.tail_bound, 9.1e-52)

    def test_zero_mean(self):
        self.assertEqual(poisson_average(lambda q: 0.25, 0, 0), (0.25, 0))
        self.assertEqual(poisson_average(lambda q: 0, 0, 1).bits_upper, math.inf)

    def test_tail_can_matter(self):
        r = poisson_average(lambda q: 0, 8, 8)
        self.assertEqual(r.partial_probability, 0)
        self.assertGreater(r.probability_upper, 0.1)
        self.assertTrue(math.isfinite(r.bits_lower))

    def test_invalid_inputs(self):
        for mean, cutoff in [(-1, 8), (math.inf, 8), (math.nan, 8), (8, 7), (1, 2.5), (0, True)]:
            with self.assertRaises(ValueError): poisson_average(lambda q: 0, mean, cutoff)
        for value in [-0.01, 1.01, math.nan, math.inf]:
            with self.assertRaises(ValueError): poisson_average(lambda q: value, 1, 4)

    def test_cutoff_tightens_bounds(self):
        a = poisson_average(lambda q: 2.0**-q, 8, 16)
        b = poisson_average(lambda q: 2.0**-q, 8, 32)
        self.assertGreaterEqual(b.partial_probability, a.partial_probability)
        self.assertLess(b.probability_upper, a.probability_upper)

if __name__ == '__main__': unittest.main()
