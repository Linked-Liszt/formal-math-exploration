from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):

    def test_indexed_roots(self):
        import sympy as s
        x = s.Symbol("x")
        roots = [s.CRootOf(x**3-x-1,i) for i in range(3)]
        z = sum(roots)
        from retrieval import certify
        self.assertEqual(certify([s.Matrix([[1,z],[z,0]])],"real"),
                         certify([s.diag(1,0)],"real"))

    def test_extremal_multiquadratic_roots(self):
        import sympy as s
        from unittest.mock import patch
        from scalars import scalar
        primes = (2,3,5,7,11,13,17)
        value = sum(s.sqrt(p) for p in primes)
        with patch.object(s, "minpoly", side_effect=AssertionError("generic elimination")):
            high = scalar(value)
            low = scalar(-value)
            self.assertEqual(scalar(high), high)
            self.assertEqual(scalar(low), low)
        self.assertEqual(high.poly, low.poly)
        self.assertEqual((high.poly.degree(),low.index,high.index), (128,0,127))
        # Independent polynomial from the three quadratic conjugations.
        t = s.Symbol("t")
        base = sum(s.sqrt(p) for p in primes[:3])
        expected = s.Poly(s.minpoly(base+2,t),t)
        self.assertEqual(scalar(base+2), s.CRootOf(expected,-1))
