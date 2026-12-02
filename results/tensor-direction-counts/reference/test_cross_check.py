from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import mpmath as mp
import sympy as sp
from reference.saxs import saxs

class Conditioning(unittest.TestCase):
    def test_close_meridians(self):
        for power in (45,90,60):
            n=10**power
            result=saxs(2,(0,0,1),[(n,n+j,0) for j in range(3)])
            self.assertEqual(result['rank'],6)
            self.assertTrue(mp.almosteq(result['kappa']/(9*n*n),1))

    def test_representatives(self):
        for k in [(0,0,0),(0,0,1)]:
            beams=[(1,0,0),(0,1,0),(1,1,0)]
            expected=saxs(2,k,beams)['kappa']
            for scale in (10,-17):
                self.assertTrue(mp.almosteq(saxs(2,k,[(scale,0,0),*beams[1:]])['kappa'],expected))

    def test_irrational_tangencies(self):
        for q in (3,5):
            k=(1,0,sp.sqrt(q))
            self.assertEqual(saxs(2,k,cones=[((0,0,1),sp.Rational(1,q+1))])['count'],1)


class AlgebraicPivot(unittest.TestCase):
    def test_zero_frequency_coordinate(self):
        for d in (7,9,13):
            t=sp.pi/d
            z=sp.cos(t)**2+sp.sin(t)**2-1
            for k,b in [((z,0,1),(1,0,0)),((1,z,0),(0,1,0)),((z,1,z),(0,0,1))]:
                out=saxs(2,k,[b])
                self.assertEqual((out['count'],out['rank']),(1,3))


if __name__ == '__main__':
    unittest.main()
