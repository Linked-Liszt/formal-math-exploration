from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import sympy as sp
from reference.recovery import partner

class AlgebraicPlate(unittest.TestCase):
    def test_exact_transmissions(self):
        z=sp.Symbol('z')
        for a in [sp.cos(2*sp.pi/7),sp.CRootOf(z**3-z-1,0),sp.cos(sp.pi/9),sp.exp(2*sp.pi*sp.I/7)]:
            with self.subTest(a=a):
                self.assertEqual(partner(1,[0],sp.eye(1),sp.eye(1),[a],[1]),(True,None))


if __name__ == '__main__':
    unittest.main()
