from itertools import combinations, product
from pathlib import Path
import csv
import sys
import unittest

import sympy as sp
from recovery import analyze, coset_plan, transform, Group, GEN, YES, NO
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import check


class Tests(unittest.TestCase):
    def test_valid(self):
        v=analyze([3,3],[(0,0),(0,1),(1,0)])
        self.assertEqual((v['D'],v['collisions'],v['known'],v['status']),(4,0,YES,GEN))

    def test_invalid(self):
        for ns,s,w in [([0],[],None),([2,4],[(0,4)],None),([3],[(1,),(1,)],None),
                       ([3],[(1,)],[]),([3],[(1,)],[1.25])]:
            with self.assertRaises(ValueError):
                analyze(ns,s,w)

    def test_klein(self):
        s=[(0,0),(0,1),(1,0)]
        w=[1+sp.I,3-2*sp.I,4+5*sp.I]
        v=analyze([2,2],s,w,'complex')
        self.assertEqual((v['known'],v['support']),(NO,GEN))
        self.assertIsNotNone(v['twin'])
        def pairs(x):
            return {k:tuple(v.as_real_imag()) for k,v in x.items()}
        check((2,2),pairs(dict(zip(s,w))),pairs(v['twin']),4)

    def test_vacancy(self):
        for ns,sites in [((18,),[[(a+6*i,) for i in range(3)] for a in [0,1,3]]),
                         ((3,3,3),[[(a,b,i) for i in range(3)] for a,b in [(0,0),(0,1),(1,0)]])]:
            x={j:v for row,vs in zip(sites,[[0,9,12],[14,5,2],[3,3,3]]) for j,v in zip(row,vs) if v}
            r=analyze(ns,x,x.values())
            self.assertEqual(r['support'],NO)
            check(ns,x,r['twin'],r['D'],True)
        x=dict(zip([(0,j) for j in range(4)]+[(1,0)],[7,7,3,5,10]))
        r=analyze([2,4],x,x.values())
        self.assertEqual((r['known'],r['support']),(GEN,NO))
        check((2,4),x,r['twin'],6,True)

    def test_row_exchange(self):
        pts=list(product(range(2),range(2),range(3)))
        for w,D in [([4,4,4,2,3,0,0,0,5],7),([4,4,4,1,1,3,0,0,5],8)]:
            x={j:v for j,v in zip(pts,w) if v}
            r=analyze((2,2,3),x,x.values())
            self.assertEqual(r['support'],NO)
            check((2,2,3),x,r['twin'],D,True)
        x={(1,0):5,(1,1):2,(1,3):1}
        x.update({(0,j):j+1 for j in range(6)})
        r=analyze((3,6),x,x.values())
        self.assertEqual(r['support'],NO)
        check((3,6),x,r['twin'],10,True)

    def test_odd_filters(self):
        for p in (5,7):
            x={(0,j):sp.Integer(j+2) for j in range(p)}
            x.update({(1,0):2,(1,1):3})
            r=analyze([p,p],x,x.values())
            self.assertEqual(r['known'],NO)
            check((p,p),x,r['twin'],r['D'])
        for p in (7,11):
            x={(a,j):(2 if j==t else 1) for a,t in zip([0,1,3],[1,2,3]) for j in range(1,p)}
            r=analyze([p,p],x,x.values())
            self.assertEqual((r['known'],r['support']),(NO,NO))
            check((p,p),x,r['twin'],r['D'],True)

    def test_exact_residual(self):
        from exact import sample
        a,b=sp.symbols('a b',real=True)
        self.assertIsNone(sample([a**2+1],[],(a,)))
        z=sample([a*a+b*b-5,a*b-2],[a-b],(a,b))
        self.assertEqual(z[a]*z[b],2)
        # Unknown-support inversion on a complex involution pair. The returned
        # algebraic weight is checked in its number field, with no tolerances.
        s=[(0,),(1,)]
        r=analyze([2],s,[1,2*sp.I],'complex')
        w=list(r['twin'].values())
        def zero(v):
            return sp.polys.numberfields.to_number_field(sp.expand(v)).coeffs()==[0]
        self.assertTrue(zero(sum(v*sp.conjugate(v) for v in w)-5))
        self.assertTrue(zero(sp.re(w[0]*sp.conjugate(w[1]))))
        self.assertFalse(any(zero(v*sp.conjugate(v)-1) for v in w))

    def test_table_transport(self):
        # Translated and reordered representative in a prime table.
        x=[(2,2),(2,0),(4,1),(1,3),(4,4),(1,0)]
        a=analyze([5,5],x)
        self.assertIn(a['known'],(GEN,YES))
        self.assertEqual(a['known'],analyze([5,5],list(reversed(x)))['known'])

    def test_every_prime_obstruction(self):
        count=0
        with (Path(__file__).resolve().parents[1]/'prime.csv').open() as f:
            for r in csv.DictReader(f):
                if r['real_known'] not in ('channel','filter','mean'):
                    continue
                ns=(int(r['p']),)*int(r['d'])
                pts=list(product(*(range(n) for n in ns)))
                s=[pts[int(i)] for i in r['sites'].split()]
                # Independent nonuniform, exact positive input.
                x={a:sp.Integer(11+j*j+3*j) for j,a in enumerate(s)}
                v=analyze(ns,x,x.values())
                self.assertEqual(v['known'],NO)
                check(ns,x,v['twin'],int(r['D']))
                count+=1
        self.assertEqual(count,13)

if __name__=='__main__':
    unittest.main()
