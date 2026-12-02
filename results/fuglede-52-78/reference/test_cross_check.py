from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import json
import tempfile
from unittest.mock import patch
import certify_height8 as height

class Replay(unittest.TestCase):
    def test_first_chart_and_corruptions(self):
        # Replay all ten proofs of the first chart. Preserve the complete mask list.
        read=Path.read_text
        class ChartVerified(Exception):
            pass

        def stop_after_first(*parts,**kwargs):
            self.assertEqual(parts,(0,'checked'))
            raise ChartVerified

        for field in (None,2,3):
            def read_manifest(p,*args,**kwargs):
                data=read(p,*args,**kwargs)
                if field and p.name=='height8-0.json':
                    rows=json.loads(data)
                    rows[0][field]='0'*64
                    return json.dumps(rows)
                return data
            with tempfile.TemporaryDirectory() as tmp, patch.object(height,'SCRATCH',Path(tmp)), patch.object(height,'print',stop_after_first,create=True), patch.object(Path,'read_text',read_manifest):
                if field:
                    with self.assertRaisesRegex(ValueError,'manifest'):
                        height.main(False)
                else:
                    with self.assertRaises(ChartVerified):
                        height.main(False)


if __name__ == '__main__':
    unittest.main()
