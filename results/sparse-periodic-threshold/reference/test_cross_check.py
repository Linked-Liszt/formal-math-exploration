from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from recovery import inequivalent

class ZeroOrbit(unittest.TestCase):
    def test_zero_self_equivalence(self):
        for n in (2,7):
            self.assertFalse(inequivalent([0]*n,[0]*n))


if __name__ == '__main__':
    unittest.main()
