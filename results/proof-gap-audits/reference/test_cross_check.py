from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import sympy as s
from branches import lift_branch

class Multiplier(unittest.TestCase):
    def test_trigonometric_phase(self):
        for angle in (s.pi/7,2*s.pi/11):
            z=s.cos(angle)+s.I*s.sin(angle)
            self.assertEqual(lift_branch(s.ones(2,1),s.ones(1),s.Matrix([z])),s.ones(1))


class RedundantDetector(unittest.TestCase):
    def test_rewritten_zero(self):
        for denominator in (13,7,9):
            a=s.pi/denominator
            z=s.cos(a)+s.I*s.sin(a)
            zero=s.sin(a)**2+s.cos(a)**2-1
            P=s.eye(2).col_join(s.eye(2))
            for first in (0,1,-2):
                u=s.Matrix([first,2])
                self.assertEqual(lift_branch(P,u,s.Matrix([first*z+zero,2*z])),u)


if __name__ == '__main__':
    unittest.main()
