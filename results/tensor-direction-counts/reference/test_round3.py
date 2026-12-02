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
        from reference.saxs import saxs
        self.assertEqual(saxs(2,(z,0,1),[(1,0,0)])["rank"], 3)
