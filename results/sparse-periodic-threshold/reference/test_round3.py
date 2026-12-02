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
        alpha = roots[1]
        from recovery import corr
        self.assertAlmostEqual(complex(corr([alpha,1])[1]),complex(alpha+s.conjugate(alpha)))

    def test_integral_cosets(self):
        import sympy as s
        from recovery import coset_reflection, vacancy_twins
        e = s.sin(s.pi/11)**2+s.cos(s.pi/11)**2-1
        self.assertEqual(coset_reflection([1,2,3,4],2+e,1), [2,1,4,3])
        self.assertEqual(vacancy_twins(6+e), vacancy_twins(6))
