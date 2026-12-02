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
        from reference.branches import lift_branch
        v = s.Matrix([alpha])
        result = lift_branch(s.Matrix([[1],[1]]),v,v)
        self.assertTrue(abs(complex(result[0]-alpha)) < 1e-14)

    def test_disguised_sizes(self):
        import sympy as s
        from reference.axis_scan import axis_scan
        from reference.exact_ct import designs
        from reference.shells import bands, pairs
        e = s.sin(s.pi/11)**2+s.cos(s.pi/11)**2-1
        for f in (axis_scan, designs):
            self.assertEqual(f(3+e), f(3))
        for f in (bands, pairs):
            self.assertEqual(f(3+e,2+e), f(3,2))
