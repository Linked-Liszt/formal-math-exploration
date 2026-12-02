from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from recovery import analyze

class FactorOrder(unittest.TestCase):
    def test_transposed_table(self):
        for i in (0,1):
            sites=[(i,j) for j in range(4)]+[(1-i,0)]
            weights=[7,7,3,5,10]
            a=analyze([2,4],sites,weights)
            b=analyze([4,2],[(y,x) for x,y in sites],weights)
            self.assertIsNotNone(a['twin'])
            self.assertEqual(b['twin'],{(y,x):w for (x,y),w in a['twin'].items()})
            for key in a:
                if isinstance(a[key],str):
                    self.assertEqual(b[key],a[key])


if __name__ == '__main__':
    unittest.main()
