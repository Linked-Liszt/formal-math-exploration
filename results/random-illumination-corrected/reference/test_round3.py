from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):
    def test_flint_laws(self):
        from flint import fmpz, fmpq
        from itertools import product
        from reference.joint import failure_probability
        f = dict.fromkeys(product(range(2),repeat=2),(1,0))
        for start in (fmpz(0),fmpq(1,3)):
            self.assertEqual(failure_probability((2,2),f,[],0,1,mask_arcs=dict.fromkeys(f,(start,1))),1)
