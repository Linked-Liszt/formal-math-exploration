from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from fractions import Fraction as Q
from reference.illumination import placement_probability
from reference.joint import failure_probability

class Sector(unittest.TestCase):
    def test_large_denominator(self):
        for bits in (70,96):
            self.assertEqual(placement_probability([[0],[0]],Q(1,2)+Q(1,2**bits)),1)

    def test_three_centers(self):
        self.assertEqual(placement_probability([[0],[0],[0]],Q(2,3)+Q(1,2**80)),1)

    def test_missing_laws(self):
        obj={(i,j):(1,0) for i in range(2) for j in range(2)}
        for sites in ([],list(obj)):
            for arcs in ({},{(0,0):(0,1)}):
                with self.assertRaisesRegex(ValueError,'mask'):
                    failure_probability((2,2),obj,sites,0,Q(1,8),mask_arcs=arcs)


class ArcStart(unittest.TestCase):
    def test_validate_before_early_success(self):
        from reference.joint import failure_probability
        obj={(x,y):(1,0) for x in range(2) for y in range(2)}
        for sites,width in (([],Q(1,2)),([(0,0)],1),(list(obj),1)):
            laws=dict.fromkeys(obj,('invalid-start',1))
            with self.assertRaisesRegex(ValueError,'mask arc'):
                failure_probability((2,2),obj,sites,0,width,mask_arcs=laws)


if __name__ == '__main__':
    unittest.main()
