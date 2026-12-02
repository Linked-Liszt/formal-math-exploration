from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

from coverage import bound_from_manifest

class Coverage(unittest.TestCase):
    def test_dispatch_preconditions(self):
        manifest=(ROOT/'certificates/manifest-13.txt').read_text()
        for old,new in [('chord-8-0','chord-8-8207'),('chord-8-0','chord-8-1'),
                        ('profile-4-8207','profile-4-4185'),('profile-4-8207','profile-4-15')]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError,'mask|vertical'):
                bound_from_manifest(13,manifest.replace(old,new))


if __name__ == '__main__':
    unittest.main()
