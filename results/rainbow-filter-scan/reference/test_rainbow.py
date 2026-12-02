import math
import unittest
from fractions import Fraction as F
from exact_inverse import extra_root, invert
from minimum import bracket, feasible
from rainbow import Band, C, DipSet, Interval, Scan, allowed, cross, dot, minimum_hits, scales, unit

T=2*math.atan(1/19)
c=F(1239842,713360)


class Planner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.scan=Scan((5,25),(0,0,-1),(11,52,6),(0,T))

    def test_filter(self):
        for f in [(1,1,1),(3,3,3),(0,2,-2),(4,0,0)]:
            self.assertTrue(allowed(f))
        for f in [(0,0,0),(2,2,2),(2,0,0),(2,1,1)]:
            self.assertFalse(allowed(f))
        self.assertEqual(len(self.scan.bands),1167)
        weak=Scan((5,9),(0,0,-1),(11,52,6),(0,T),include_weak=True)
        self.assertIn((2,2,2),[b.hkl for b in weak.bands])
        self.assertNotIn((2,0,0),[b.hkl for b in weak.bands])

    def test_design(self):
        self.assertEqual(self.scan.gaps(),[])
        self.assertEqual(len(self.scan.band_map()),309)
        for e,n in [(5,1),(7,2),(12,6),(25,46)]:
            self.assertEqual(len(self.scan.dips(e).angles),n)

    def test_shorter_design(self):
        u,v=(1000,211,115),(1000,110,110)
        duration=math.acos(dot(unit(u),unit(v)))
        scan=Scan((5,25),cross(v,u),u,(0,duration))
        self.assertAlmostEqual(math.degrees(duration),5.605840242397,places=8)
        self.assertTrue(all(g.hi-g.lo<2e-13 for g in scan.gaps()))

    def test_published_rounded_geometry(self):
        for u,a,n,left in [((.98,.77,1),(.24,1,-.92),7,5.5352),
                           ((-.92,-.74,-1),(-.18,-.96,1),6,5.5223)]:
            scan=Scan((5,22),a,u,(-math.pi/72,math.pi/72))
            self.assertEqual(len(scan.gaps()),n)
            self.assertAlmostEqual(scan.gaps()[0].hi,left,places=4)

    def test_positive_and_complete(self):
        s=self.scan
        d=s.dips(7)
        self.assertEqual([round(x.lo,8) for x in s.invert(d)],[7,21])
        self.assertEqual([round(x.lo,8) for x in s.invert(d,True)],[7])
        d12=s.dips(12)
        self.assertEqual(len(s.invert(DipSet(d12.angles[:2]))),1)
        self.assertGreater(len(s.invert(DipSet(d12.angles[:1]))),1)
        self.assertEqual(minimum_hits(s,[(1,t) for t in d12.angles[:2]],Interval(5,25)),(0,1))
        self.assertIsNone(minimum_hits(s,[(1,t) for t in d.angles],Interval(5,25)))
        obs=[(k,DipSet(data.angles[:1])) for k,data in [(7,d),(12,d12)]]
        sol=scales(s,obs,Interval(.8,1.2))
        self.assertEqual(len(sol),1)
        self.assertAlmostEqual(sol[0].lo,1)
        self.assertFalse(s.invert(DipSet((.001,.017,.053))))
        self.assertFalse(s.invert(DipSet(),True))
        prior=Scan((5.49,5.51),(0,0,-1),(11,52,6),(0,T))
        self.assertEqual(len(prior.invert(prior.dips(5.5))),1)

    def test_persistent_and_empty(self):
        s=Scan((4,9),(1,0,0),(1,0,0),(0,2),constant=1)
        self.assertTrue(s.dips(4).whole)
        self.assertGreaterEqual(len(s.invert(DipSet(whole=True),True)),2)
        self.assertFalse(s.invert(DipSet((1,)),True))
        self.assertTrue(s.invert(DipSet((1,))))
        gaps=s.invert(DipSet(),True)
        self.assertTrue(any(i.contains(4.1) for i in gaps))
        self.assertFalse(any(i.contains(4) for i in gaps))
        self.assertEqual(s.invert(DipSet()),[Interval(4,9)])

    def test_stationary_and_chart_edges(self):
        b=Band((1,1,1),1,0,1,0)
        self.assertEqual(b.roots(1,0,2*math.pi).angles,(0,math.pi,2*math.pi))
        self.assertEqual(b.swept(0,math.pi),(1,math.inf))
        s=Scan((4,4),(1,0,0),(1,0,0),(1,1),constant=1)
        self.assertEqual(s.invert(s.dips(4),True),[Interval(4,4)])
        self.assertEqual(s.gaps(),[])

    def test_ambiguity(self):
        a=(831,472,309)
        beam=tuple(x+1e-5*y for x,y in zip(unit(a),unit((-472,831,0))))
        s=Scan((5,25),a,beam,(-math.pi,math.pi))
        for f in ((1,1,-1),(1,-1,1)):
            e=next(b.energy(0) for b in s.bands if b.hkl==f)
            x,y=s.dips(e),s.dips(3*e)
            self.assertEqual(len(x.angles),2)
            self.assertEqual(len(y.angles),2)
            for t,v in zip(x.angles,y.angles):
                self.assertAlmostEqual(t,v,places=9)

    def test_exact_inverse(self):
        args=((5,25),c,(0,0,-1),(11,52,6),(0,F(1,19)),[F(1,32)])
        pos=invert(*args)
        full=invert(*args,complete=True)
        self.assertEqual(len(pos),283)
        self.assertEqual(full,[F(123,2227),F(41,695),F(164,2473),F(451,6539),
                               F(451,6397),F(164,1839)])
        t=2*math.atan(1/32)
        model=self.scan.invert(DipSet((t,)),True)
        self.assertEqual(len(model),len(full))
        for x,y in zip(full,model):
            self.assertAlmostEqual(float(x)*C*math.sqrt(2861),y.lo)
        self.assertFalse(extra_root((1,-2,1),[F(1)],F(0),F(2)))
        self.assertTrue(extra_root((0,0,0),[F(1)],F(0),F(2)))

    def test_close_dilation_rivals(self):
        arc=(-F(1,10**6),F(1,10**6))
        xs=invert((5,25),c,(1,0,0),(0,1000,1001),arc,[0],complete=True)
        for nominal in (F(4,1000),F(8,1000)):
            self.assertIn(nominal,xs)
            self.assertIn(F(1000,1001)*nominal,xs)

    def test_minimum(self):
        lo,hi=bracket('3.2','3.6',c,32)
        target=math.acos(C*math.sqrt(3)/3.6)-math.acos(C*math.sqrt(3)/3.2)
        self.assertLessEqual(4*math.atan(lo),target)
        self.assertGreaterEqual(4*math.atan(hi),target)
        self.assertLessEqual(hi-lo,F(1,2**33))
        self.assertIsNone(bracket(1,4,c,3))
        self.assertEqual(bracket(5,5,c,3),(0,0))

    def test_polynomial_decision(self):
        try:
            import z3
        except ImportError:
            self.skipTest("optional exact solver")
        geometry=((0,0,-1),(1,0,0))
        self.assertTrue(feasible('2.9','3.1',1,F(1,8),geometry=geometry))
        self.assertFalse(feasible('2.9','3.1',1,0,geometry=geometry))
        self.assertTrue(feasible(3,3,1,0,geometry=geometry))

    def test_angle_error(self):
        b=next(b for b in self.scan.bands if b.hkl==(1,1,-1))
        slope,energy,direct=b.angle_error(.05,.0001)
        self.assertAlmostEqual(slope,.803640318010792)
        ratio=b.energy(.0501)/b.energy(.05)
        self.assertLess(abs(ratio-1),energy)
        self.assertLess(abs(1/ratio-1),direct)
        d=self.scan.dips(7)
        boxes=[(t-1e-6,t+1e-6) for t in d.angles]
        feasible=self.scan.invert_angle_intervals(boxes)
        self.assertTrue(any(x.contains(7) for x in feasible))
        self.assertTrue(any(x.contains(21) for x in feasible))
        self.assertFalse(any(x.contains(14) for x in feasible))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            Scan((4,9),(0,0,0),(1,0,0),(0,3))
        with self.assertRaises(ValueError):
            self.scan.invert(DipSet((T+1,)))
        with self.assertRaises(ValueError):
            self.scan.dips(30)


if __name__=='__main__':
    unittest.main()
