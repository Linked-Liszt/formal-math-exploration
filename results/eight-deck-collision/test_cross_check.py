from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == 'reference' else HERE
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reference'))

import os
import subprocess
import tempfile

class FamilyInput(unittest.TestCase):
    def test_zero_difference(self):
        with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as work:
            binary = Path(work) / 'families'
            subprocess.run(['g++','-std=c++20','-O2',ROOT/'families.cpp','-o',binary],check=True)
            for n,k,mode in [(8,8,'all'),(9,7,'mirror')]:
                run = subprocess.run([binary,str(n),str(k),mode],input='.'*n+'\n',text=True,capture_output=True)
                self.assertNotIn('PAIR',run.stdout)
                self.assertNotEqual(run.returncode,0)


class MirrorCompletion(unittest.TestCase):
    def test_asymmetric_free_sites(self):
        with tempfile.TemporaryDirectory() as work:
            exe=Path(work)/'families'
            subprocess.run(['c++','-std=c++20','-O2',ROOT/'families.cpp','-o',exe],check=True)
            for n,k in (('3bad','2'),('4','2.5'),('5','2x')):
                run=subprocess.run([exe,n,k],text=True,capture_output=True)
                self.assertNotEqual(run.returncode,0)
                self.assertIn('integer',run.stderr)
            for row in ('..+','..-','+..','.-..','...+'):
                out=subprocess.check_output([exe,str(len(row)),'2','mirror'],text=True,input=row+'\n')
                self.assertNotIn('PAIR',out)


if __name__ == '__main__':
    unittest.main()
