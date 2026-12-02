from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from fractions import Fraction
from math import pi
from rainbow import Scan, DipSet, Interval, intersect, minimum_hits, scales

class BoundaryGeometry(unittest.TestCase):
    def test_tangent(self):
        for beam in ((4,0,1),(4,1,0)):
            scan=Scan((1,15),(2,3,5),beam,(-pi,pi),constant=1,keep=lambda f:f==(1,1,1))
            band,=scan.bands
            try:
                dips=scan.dips(band.energy(band.phase))
                self.assertEqual(len(dips.angles),1)
                self.assertTrue(scan.invert(DipSet((band.phase,)),complete=True))
            except ArithmeticError as err:
                self.assertIn('undetermined',str(err))

    def test_endpoint_and_scale(self):
        for scale in (1,1e-210,1e-250,1e210,10**500):
            scan=Scan((2,5),(0,0,-scale),(scale,0,0),(0,pi/2),constant=Fraction(1),keep=lambda f:f==(1,1,1))
            self.assertTrue(scan.band_map())
            self.assertFalse(any(g.contains(3) for g in scan.gaps()))
            self.assertEqual(scan.dips(3).angles,(0.,pi/2))

    def test_empty_prior(self):
        scan=Scan((3,3),(1,0,0),(1,0,0),(0,1),constant=1)
        for prior in (Interval(3,3,False,False),Interval(3,3,True,False)):
            self.assertIsNone(intersect(prior,Interval(3,3)))
            self.assertIsNone(intersect(Interval(3,3),prior))
            self.assertIsNone(minimum_hits(scan,[(1,0)],prior))
            self.assertFalse(scales(scan,[],prior))


class ObservationCells(unittest.TestCase):
    def test_stationary_closed_endpoint(self):
        from math import sqrt
        e=sqrt(3)
        for window in ((1.7,e),(e,e),(e,1.8)):
            scan=Scan(window,(1,1,1),(1,1,1),(0,1),constant=1,keep=lambda h:h==(1,1,1))
            self.assertTrue(scan.dips(e).whole)
        for e in (Fraction(7,3),Fraction(12,5),Fraction(17,7)):
            scan=Scan((2,3),(1,0,0),(1,0,0),(0,1),constant=e/4,keep=lambda h:h==(4,0,0))
            self.assertTrue(scan.dips(e).whole)
            self.assertTrue(scan.dips(float(e)).whole)
            self.assertFalse(any(g.contains(e) or g.contains(float(e)) for g in scan.gaps()))
            expected = {Interval(e, e), Interval(float(e), float(e))}
            self.assertEqual(set(scan.invert(DipSet(whole=True), complete=True)), expected)

    def test_stationary_hit_determines_union(self):
        from math import sqrt
        for c in (1, 2, 4):
            e = 4*c*sqrt(2)
            scan = Scan((5*c, 6*c), (1,0,0), (1,0,1), (-.1,.1), constant=c,
                        keep=lambda f: f in ((0,0,4), (4,0,0)))
            self.assertEqual(scan.dips(e), DipSet(whole=True))
            self.assertEqual(scan.invert(DipSet(whole=True), True), [Interval(e,e)])

    def test_asymmetric_cell_and_angular_restriction(self):
        for unit in (Fraction(1), Fraction(1,2), Fraction(2)):
            c=unit*(2-Fraction(3,2**54))/4
            for angles,n in (((-.1,.1),2),((.6,.7),0),((-.8,-.6),0)):
                scan=Scan((unit,3*unit),(0,0,1),(1,0,0),angles,constant=c,keep=lambda h:h==(4,0,0))
                self.assertEqual(len(scan.dips(float(2*unit)).angles),n)
            scan=Scan((unit,3*unit),(0,0,1),(1,0,0),(-.1,.1),constant=c,keep=lambda h:h==(4,0,0))
            # This time the minimum really is *inside* the rounding cell.
            near = unit*(2-Fraction(1,2**55))/4
            remote=Scan((unit,3*unit),(0,0,1),(1,0,0),(.6,.7),constant=near,keep=lambda h:h==(4,0,0))
            self.assertEqual(remote.dips(2*unit),DipSet())
            for flags in ((True,False),(False,True),(False,False)):
                self.assertEqual(scales(scan,[(unit,DipSet((0,)))],Interval(2,2,*flags),True),[])


if __name__ == '__main__':
    unittest.main()
