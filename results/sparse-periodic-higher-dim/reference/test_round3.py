from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):
    def test_intrinsic_orbits(self):
        import sympy as s
        from itertools import product
        from recovery import Group, equivalent
        g = Group((2,3))
        z = s.sqrt(7+4*s.sqrt(3))-2-s.sqrt(3)
        angle = s.pi/11
        t = s.Symbol('t')
        root = s.CRootOf(t**3-t-1,0)
        zeros = [0,z,s.sin(angle)**2+s.cos(angle)**2-1, root**3-root-1,
                 s.Mul(s.sqrt(2)+1,1/s.sqrt(3+2*s.sqrt(2)),evaluate=False)-1]
        points = tuple(g.points())
        supports = [tuple(site for j,site in enumerate(points) if mask & (1 << j))
                    for mask in range(1 << len(points))]
        for zero in zeros:
            for scale in (1,2):  # all automorphisms of C2 x C3
                for support in supports:
                    signal = {(a,(b*scale)%3):j+1 for j,(a,b) in enumerate(support)}
                    spelled = {(a,b+zero):v+zero for (a,b),v in signal.items()}
                    original = {pt:j+1 for j,pt in enumerate(support)}
                    self.assertTrue(equivalent(g, original, spelled))
                    self.assertTrue(equivalent(g, spelled, spelled))
                    for shift in product(range(2),range(3)):
                        for sign in (-1,1):
                            moved = {((shift[0]+sign*a)%2,(shift[1]+sign*b)%3):v
                                     for (a,b),v in signal.items()}
                            self.assertTrue(equivalent(g, spelled, moved))
        # Every coordinate relabelling transports intrinsic pairs together,
        # including for complex weights, which conjugate under reversal.
        g = Group((5,))
        source = {(0,):1+s.I, (1,):2, (3,):3-s.I}
        for zero in zeros:
            for multiplier in (1,2,3,4):
                image = {((multiplier*j)%5+zero,):w+zero for (j,),w in source.items()}
                self.assertTrue(equivalent(g, image, image))
                for shift in range(5):
                    for sign in (1,-1):
                        partner = {((multiplier*(shift+sign*j))%5,):
                                   s.I*(w if sign==1 else s.conjugate(w))
                                   for (j,),w in source.items()}
                        self.assertTrue(equivalent(g, image, partner))
        # A general change of lag labels is not an intrinsic motion.
        g = Group((5,))
        self.assertFalse(equivalent(g,{(0,):1,(1,):2},{(0,):1,(2,):2}))

    def test_indexed_roots(self):
        import sympy as s
        x = s.Symbol("x")
        roots = [s.CRootOf(x**3-x-1,i) for i in range(3)]
        z = sum(roots)
        from recovery import analyze
        self.assertEqual(analyze([2,3],[(0,0)],[1+z]), analyze([2,3],[(0,0)],[1]))
