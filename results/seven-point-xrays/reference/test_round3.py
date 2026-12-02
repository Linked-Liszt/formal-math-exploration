from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):
    def test_integral_flint(self):
        from flint import fmpq
        from switch import Specimen
        y = fmpq(2,1)
        specimen = Specimen([(0,0),(3,0),(0,y)], [])
        self.assertTrue(specimen.contains((0,y)))
        self.assertEqual(specimen.count((0,0),(0,y)),3)
