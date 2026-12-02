from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from decimal import Decimal
from fractions import Fraction
from criteria import decide

class ExactSources(unittest.TestCase):
    def test_large_ratio(self):
        for e in (5000,5300):
            d=10**e+1
            ratio=decide([(t,0) for t in (0,1,2,d)])['ratio']
            n,q=map(Decimal,ratio.split('/'))
            self.assertEqual(Fraction(n)/Fraction(q),Fraction(2*(d-1),d))

    def test_reversed_box(self):
        for box in [(3,-1,2,-2),(0,1,1,0)]:
            with self.assertRaisesRegex(ValueError,'box'):
                decide([(t,0) for t in (0,1,2,5)],box)


class SequenceBox(unittest.TestCase):
    def test_sequence_bounds(self):
        from array import array
        from tempfile import TemporaryDirectory
        import json
        sources=json.loads((ROOT.parent/'seven-point-xrays/box4.json').read_text())['3/2/avoid']['sources']
        for box in (array('i',[0,3,0,3]),((0,0),array('i',[3,3])),memoryview(bytes([0,3,0,3]))):
            with TemporaryDirectory() as work:
                self.assertIn('collision',decide(sources,box,Path(work)/'instance')['status'])


if __name__ == '__main__':
    unittest.main()
