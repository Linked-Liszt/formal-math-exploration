"""Mass-13 positive through unrestricted profile discovery and spectral search."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import certify_profiles as cp
sys.path.insert(0,str(ROOT/"reference"))
from spectral import analyze


class Discovery(unittest.TestCase):
    def test_six_direction_graph(self):
        class Leaves(set):
            def __contains__(self, key):
                self.add(key)
                return False

        with tempfile.TemporaryDirectory() as work:
            path = Path(work)/'discovery.cnf'
            # At mass p, a vertical-uniform projection is a graph. Enumerate
            # the six-good-direction domain in the same orbit order as certify.
            for height in range(2, cp.P):
                for mask in cp.masks(cp.P, 6):
                    leaves = Leaves()
                    formula, count = cp.table_cnf(mask, height, 1, leaves)
                    if not count:
                        continue
                    formula.to_file(path)
                    for solver in ('kissat', 'cadical'):
                        self.assertEqual(subprocess.run([solver,'-q',path],capture_output=True).returncode,10)
                    for key in leaves:
                        points = [(x,y,0) for (x,y),v in zip(cp.GRID,key) if v]
                        self.assertEqual(len(points),cp.P)
                        self.assertTrue(analyze(cp.P,3,points)['spectral'])
                    self.assertTrue(leaves)
                    return
        self.fail("no spectral graph recovered")
