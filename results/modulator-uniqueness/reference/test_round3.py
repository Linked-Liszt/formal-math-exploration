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
        from reference.recovery import analyze_frame
        self.assertTrue(analyze_frame(s.Matrix([[alpha]])).uniform)

    def test_integral_controls(self):
        import sympy as s
        from reference.designs import lanes
        from reference.recovery import shifted_fourier_partner
        e = s.sin(s.pi/11)**2+s.cos(s.pi/11)**2-1
        self.assertEqual(lanes(3+e), lanes(3))
        for shift in (s.Integer(1),1+e):
            self.assertEqual(shifted_fourier_partner(3,[0,1],[2,3],shift),
                             shifted_fourier_partner(3,[0,1],[2,3],1))
