from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):
    def test_flint_box(self):
        import json
        import tempfile
        from flint import fmpq
        from criteria import decide
        sources = json.loads((ROOT.parent/"seven-point-xrays/box4.json").read_text())["3/2/avoid"]["sources"]
        with tempfile.TemporaryDirectory() as work:
            self.assertEqual(decide(sources, [fmpq(0),3,0,3], Path(work)/"run")["status"], "collision")
