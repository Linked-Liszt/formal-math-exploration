import unittest
from fractions import Fraction as F
from itertools import product
from .illumination import (phase_unique, sector_unique, partner,
                           placement_probability as prob, placements)


class IlluminationTests(unittest.TestCase):
    shape = (2,2)
    points = tuple(product(range(2), repeat=2))
    f = dict(zip(points,[(1,0),(3,0),(4,0),(2,0)]))
    mask = dict(zip(points,[(1,0),(1,F(1,11)),(1,0),(1,0)]))

    def test_two_phases(self):
        p,q,r,s = self.points
        self.assertFalse(phase_unique(self.shape,self.f,[p,s]))
        g = partner(self.shape,self.f,self.mask,[p,s])
        self.assertEqual([g[x] for x in self.points],
                         [(2,0),(4,F(10,11)),(3,F(10,11)),(1,0)])
        self.assertTrue(phase_unique(self.shape,self.f,[p,q]))
        self.assertTrue(phase_unique(self.shape,self.f,[p,q,s]))
        self.assertIsNone(partner(self.shape,self.f,self.mask,[p,q]))
        self.assertIsNone(partner(self.shape,self.f,self.mask,[p,q],
                                  allowed={p:[0,F(1,2)],q:[0]}))

    def test_repeated_magnitudes(self):
        f = {x:(1,0) for x in self.f}
        self.assertIsNotNone(partner(self.shape,f,self.mask,self.points[::3]))
        self.assertIsNone(partner(self.shape,f,f,self.points[::3]))

    def test_sector(self):
        w = F(1,8)
        f = dict(self.f)
        f[self.points[-1]] = 2,w
        self.assertFalse(sector_unique(self.shape,f,self.points,0,w))
        g = partner(self.shape,f,self.mask,self.points,sector=(0,w))
        self.assertEqual([g[x] for x in self.points],
                         [(2,0),(4,w-F(1,11)),(3,w-F(1,11)),(1,w)])
        outside = dict(self.mask)
        outside[self.points[1]] = 1,F(1,4)
        self.assertIsNone(partner(self.shape,f,outside,self.points,sector=(0,w)))
        self.assertEqual(prob([[0,w],[0,0]],w),w)
        self.assertEqual(prob([[0,0],[0,0]],w),2*w)
        f[self.points[1]] = 3,w
        self.assertTrue(sector_unique(self.shape,f,self.points,0,w))
        self.assertEqual(prob([[0,w],[0,w]],w),0)

    def test_zeros(self):
        tri = {p:(1,0) for p in self.points[:3]}
        self.assertTrue(phase_unique(self.shape,tri,self.points[:2]))
        self.assertTrue(phase_unique(self.shape,tri,[],exact_support=True))
        self.assertFalse(sector_unique(self.shape,tri,self.points[:2],0,0))
        self.assertTrue(sector_unique(self.shape,tri,self.points[:2],0,0,
                                      require_nonzero=True))

    def test_wide(self):
        self.assertEqual(prob([[0],[0],[0]],F(1,2)),F(3,4))
        self.assertEqual(prob([[0,F(1,2)],[0,F(1,2)]],F(1,2)),0)
        self.assertEqual(prob([[0,F(1,2)],[0]],F(1,2)),1)
        self.assertEqual(prob([[0],[0],[0]],F(2,3)),1)

    def test_amplitude(self):
        mask = {p:(i+1,v) for i,(p,(_,v)) in enumerate(self.mask.items())}
        g = partner(self.shape,self.f,mask,self.points[::3])
        self.assertEqual(g[self.points[0]], (8,0))
        self.assertEqual(g[self.points[-1]], (F(1,4),0))

    def test_reject(self):
        with self.assertRaises(ValueError):
            list(placements(self.shape,self.points[:2]))
        with self.assertRaises(ValueError):
            partner(self.shape,self.f,{},self.points)
        with self.assertRaises(ValueError):
            sector_unique(self.shape,self.f,self.points,F(1,4),F(1,4))

    def test_joint(self):
        from .joint import failure_probability
        f = dict(self.f)
        f[self.points[-1]] = 2,F(1,8)
        self.assertEqual(failure_probability(self.shape,f,self.points,0,F(1,8)),F(1,8))
        f = {p:(1,0) for p in product(range(2),range(3))}
        # Three feasible placements. Each tests a different independent relative phase.
        self.assertEqual(failure_probability((2,4),f,[(0,1),(0,2)],0,F(1,4),
                                              require_nonzero=True),F(7,8))

    def test_nonuniform(self):
        from .joint import failure_probability
        w = F(1,8)
        f = {p:(1,0) for p in self.points}
        arcs = {p:(0,F(1,100)) for p in self.points}
        self.assertEqual(failure_probability(self.shape,f,self.points,0,w,mask_arcs=arcs),1)
        arcs[self.points[0]] = F(1,2),F(1,100)
        self.assertEqual(failure_probability(self.shape,f,self.points,0,w,mask_arcs=arcs),0)

    def test_tight_as_extra_prior(self):
        from .joint import failure_probability
        w = F(1,8)
        f = dict(self.f)
        f[self.points[3]] = 2,w
        self.assertEqual(failure_probability(self.shape,f,self.points,0,w,tight=True),w)
        self.assertIsNotNone(partner(self.shape,f,self.mask,self.points,sector=(0,w),tight=True))
        # Both endpoints occur but on different constant-phase orbits. An
        # admitted twin must now attain the same endpoints, an extra equality.
        f[self.points[3]] = 2,0
        f[self.points[1]] = 3,w
        f[self.points[2]] = 4,w
        self.assertEqual(failure_probability(self.shape,f,self.points,0,w),2*w)
        self.assertEqual(failure_probability(self.shape,f,self.points,0,w,tight=True),0)
        self.assertTrue(sector_unique(self.shape,f,self.points,0,w,tight=True))

    def test_translation_measurements(self):
        import sympy as sp
        from math import lcm
        from collections import defaultdict
        shape = (2,3)
        mask = {p:(j+1,F(j*j,12)) for j,p in enumerate(product(*map(range,shape)))}
        f = {p:(j+2,F(j,6)) for j,p in enumerate(self.points)}
        g = partner(shape,f,mask,[(0,1)])
        self.assertEqual(set(g),{(x,y+1) for x,y in f})
        self.assertEqual(g[0,1][1],f[0,1][1])
        den = lcm(*(F(v).denominator for table in (mask,f,g) for _,v in table.values()))
        z = sp.Symbol('z')
        cyclotomic = sp.cyclotomic_poly(den,z)
        def correlations(obj):
            coeff = defaultdict(int)
            for x,(a,u) in obj.items():
                for y,(b,v) in obj.items():
                    lag = tuple(i-j for i,j in zip(x,y))
                    angle = (u+mask[x][1]-v-mask[y][1])%1
                    coeff[lag] += a*b*mask[x][0]*mask[y][0]*z**int(den*angle)
            return {p:sp.rem(poly,cyclotomic,z) for p,poly in coeff.items()}
        self.assertEqual(correlations(f),correlations(g))

    def test_joint_shared_character(self):
        from .joint import failure_probability
        f = {p:(1,0) for p in product(range(2),range(3))}
        p = failure_probability((2,4),f,[(0,2),(1,2)],0,F(1,4),require_nonzero=True)
        self.assertEqual(p,F(3,4))
