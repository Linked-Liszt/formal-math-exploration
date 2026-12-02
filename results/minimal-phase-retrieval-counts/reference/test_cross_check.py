from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import json
from unittest.mock import patch
import vinzant

class VinzantControl(unittest.TestCase):
    def test_erased_rows(self):
        frame=json.loads((ROOT/'vinzant.json').read_text())
        read=Path.read_text
        for count in (4,1):
            altered=[[[0,0]]*4 for _ in range(count)]+frame[count:]
            with self.subTest(count=count), patch.object(Path,'read_text',lambda p: json.dumps(altered) if p.name=='vinzant.json' else read(p)):
                with self.assertRaisesRegex(ValueError,'kernel'):
                    vinzant.check()


if __name__ == '__main__':
    unittest.main()
