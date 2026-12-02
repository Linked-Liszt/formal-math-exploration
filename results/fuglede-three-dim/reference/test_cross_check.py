from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import tempfile
from unittest.mock import patch
import certify_profiles as cp

class ProfileControl(unittest.TestCase):
    def test_full_catalogue_and_rotations(self):
        original=cp.table_cnf
        def require_full(mask,h,m,excluded,*args,**kwargs):
            self.assertFalse(args or kwargs)
            self.assertEqual(h,7)
            return original(mask,h,m,excluded)
        with tempfile.TemporaryDirectory() as tmp, patch.object(cp,'SCRATCH',Path(tmp)), patch.object(cp,'table_cnf',require_full):
            cp.positive()
            cp.positive(2)


if __name__ == '__main__':
    unittest.main()
