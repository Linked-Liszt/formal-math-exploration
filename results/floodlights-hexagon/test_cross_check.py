import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent


class Relaxation(unittest.TestCase):
    def test_survival_exit(self):
        # The first case is the referee's 20,852-target trial at size 25.
        cases = [
            ('verify.py','25','--R','2','--L','3','--Y','2','--phase-b','.5',
             '--stretch','1.0002','--subdiv','9'),
            ('verify.py','26'),
            ('tail.py','25','3','4','2','10','9','.5'),
            ('tail.py','26','3','4','2','10','9','.5'),
        ]
        with tempfile.TemporaryDirectory() as work:
            env = os.environ.copy()
            if not env.get('FLOOD_GRAPH'):
                binary = Path(work)/'graph'
                subprocess.run(['c++','-std=c++17','-O3',ROOT/'graph.cpp','-o',binary],check=True)
                env['FLOOD_GRAPH'] = str(binary)
            for script,*args in cases:
                with self.subTest(script=script,args=args):
                    result = subprocess.run([sys.executable,ROOT/script,*args],env=env,
                                            text=True,capture_output=True)
                    self.assertIn('relaxation survives',result.stdout)
                    self.assertEqual(result.returncode,1)


if __name__ == '__main__':
    unittest.main()
