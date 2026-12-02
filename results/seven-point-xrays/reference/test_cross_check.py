from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from switch import Specimen

class LatticeDomain(unittest.TestCase):
    square=[(0,0),(2,0),(2,2),(0,2)]
    def test_membership(self):
        obj=Specimen(self.square,[])
        for point in ((.5,.5),(False,1)):
            with self.assertRaisesRegex(ValueError,'integer'):
                obj.contains(point)

    def test_constructor(self):
        for vertex in self.square[:2]:
            with self.assertRaisesRegex(ValueError,'distinct'):
                Specimen(iter(self.square+[vertex]),[])


class IntegerProtocol(unittest.TestCase):
    def test_external_integer_types(self):
        from enum import IntEnum
        import numpy as np
        import sympy as sp
        class Coord(IntEnum):
            ZERO=0
        for zero in (Coord.ZERO,np.int64(0),sp.Integer(0)):
            obj=Specimen([(zero,0),(3,0),(0,3)],[])
            self.assertTrue(obj.contains((zero,1)))
            self.assertEqual(obj.count((zero,1),(1,zero)),3)


if __name__ == '__main__':
    unittest.main()
