"""Positive tests with free masks or frequencies. The assumed mass is explicit."""
from pathlib import Path
from itertools import product
import subprocess
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from projections import masks, projection
sys.path.insert(0,str(ROOT/"reference"))
from finite_grid import find_spectrum, is_spectrum


class Discovery(unittest.TestCase):
    def test_free_profile_mask(self):
        with tempfile.TemporaryDirectory() as work:
            exe=Path(work)/'profiles'
            catalogue=Path(work)/'profiles.txt'
            subprocess.run(['c++','-std=c++17','-O3',ROOT/'profiles.cpp','-o',exe],check=True)
            with catalogue.open('w') as out:
                subprocess.run([exe,'13','4'],stdout=out,check=True)
            for mask in masks(13,8):
                counts=projection(13,mask,6,catalogue)
                if counts is not None:
                    break
            else:
                self.fail('no feasible projection')
            self.assertEqual(sum(counts),26)
            uniform=[]
            for s in range(14):
                bins=[0]*13
                for (x,y),w in zip(product(range(13),repeat=2),counts):
                    bins[x if s==13 else (y-s*x)%13]+=w
                self.assertLessEqual(max(bins),6)
                if bins==[2]*13:
                    uniform.append(s)
            self.assertEqual(tuple(uniform),mask)

    def test_blind_spectrum(self):
        e=[(x,(x**7+3*x+2)%13,(x*x)%13) for x in range(13)]
        b=find_spectrum(13,e)
        self.assertIsNotNone(b)
        self.assertTrue(is_spectrum(13,e,b))
