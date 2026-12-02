import unittest
import sympy as sp
from .certificates import CASES,certify,rational,roots
from .generic import split_fiber
from .recovery import analyze,analyze_frame,partner,fourier
from .designs import pinhole,lanes

F='fourier'
Q='inverse_fourier'

def plate(ph):
    return [(a+sp.I*b)/c for a,b,c in ph]

def equal_data(A,x,y):
    return all(sp.simplify(abs(a)**2-abs(b)**2)==0 for a,b in zip(A*x,A*y)) and (x*x.H-y*y.H).applyfunc(sp.simplify)!=sp.zeros(len(x))

class RecoveryTests(unittest.TestCase):
    def test_all_cyclic_certificates(self):
        for n,s,extra,ph in CASES:
            with self.subTest(n=n,s=s):
                self.assertTrue(certify(n,s,ph,extra))
                r=analyze(n,range(s),F,Q,plate(ph),solver=False)
                self.assertIs(r.generic,True)
                self.assertIs(r.uniform,not bool(extra))
        for n,s,w in [(9,3,'330233232'),(13,4,'3302332321121'),(14,4,'33023323211210'),(15,4,'330233232112102')]:
            self.assertTrue(analyze(n,range(s),F,Q,plate(roots(w)),solver=False).uniform)
    def test_ambiguous_open_sets(self):
        for n in range(6,12):
            s=3 if n<8 else 4
            r=analyze(n,range(s),F,Q,plate(roots('10203333103'[:n])),solver=False)
            self.assertIs(r.uniform,False)
            self.assertIs(r.generic,True)
            self.assertEqual(r.pair[0][0],1)
            self.assertEqual(r.pair[1][0],0)
    def test_fresnel(self):
        for word in ['002022220020','2202222220020020']:
            self.assertTrue(analyze(len(word),range(4),'fresnel',Q,plate(roots(word)),solver=False).uniform)
    def test_two_dimensions(self):
        for shape,S,word,extra in [((2,3),[0,1,3],'102033',2),((2,4),[0,1,4],'33023323',0),((4,4),[0,1,4,5],'3302332321121021',0)]:
            self.assertTrue(certify(len(word),len(S),roots(word),extra,shape,S))
        # All phase plates on the Klein four group fail, but amplitude freedom works.
        U=fourier((2,2))
        h=sp.Matrix([1,0,1,1+sp.I])/4
        d=2*U*h
        self.assertTrue(analyze((2,2),[0,1],U,U.H,d).uniform)
        d=plate(list(map(rational,[0,1,2,3])))
        bad=analyze((2,2),[0,1],U,U.H,d)
        self.assertFalse(bad.generic)
        self.assertTrue(equal_data(U.H*sp.diag(*d)*U[:,:2],*bad.pair))
    def test_algebraic_pencil(self):
        d=plate([rational(t) for t in (1,2,-10,-3,5,4)])
        r=analyze((2,3),[0,1,3],F,Q,d)
        self.assertEqual((r.generic,r.uniform),(True,False))
        U=fourier((2,3))
        A=(U.H*sp.diag(*d)*U[:,[0,1,3]]).evalf(50)
        x,y=[v.evalf(50) for v in r.pair]
        self.assertLess(max(abs(abs(a)**2-abs(b)**2) for a,b in zip(A*x,A*y)),sp.Rational(1,10**40))
        self.assertGreater((x*x.H-y*y.H).norm().evalf(),sp.Rational(1,10**10))

    def test_four_pixel_geometry(self):
        U=fourier((4,))
        h=sp.Matrix([1,1,sp.I,0])/3
        d=2*U*h
        self.assertTrue(analyze(4,[0,1],U,U.H,d).uniform)
        ph=list(map(rational,[6,6,0,4]))
        self.assertTrue(analyze(4,[0,2],F,Q,plate(ph)).uniform)
        bad=analyze(4,[0,1],F,Q,plate(ph))
        self.assertIs(bad.uniform,False)
        self.assertTrue(equal_data(U.H*sp.diag(*plate(ph))*U[:,:2],*bad.pair))
    def test_nonspanning_and_given_object(self):
        U=sp.eye(3)
        r=analyze(3,[0,2],U,U,[1,1,0])
        self.assertTrue(equal_data(sp.diag(1,1,0)*U[:,[0,2]],*r.pair))
        U=sp.eye(2)
        x=sp.Matrix([1,sp.sqrt(2)])
        unique,y=partner(2,[0,1],U,U,[1,1],x)
        self.assertFalse(unique)
        self.assertTrue(equal_data(U,x,y))
        self.assertEqual(partner(2,[0,1],U,U,[1,1],[0,0]),(True,None))
        self.assertTrue(analyze(1,[0],sp.eye(1),sp.eye(1),[2]).uniform)
    def test_pinhole_and_lanes(self):
        B=[1,2,4,8]
        V=sp.Matrix([[1,t,t*t] for t in B])
        self.assertTrue(pinhole(V,B).uniform)
        bad=pinhole(sp.eye(3),B[:3])
        self.assertTrue(bad.generic)
        self.assertFalse(bad.uniform)
        self.assertEqual([v.dot(v) for v in bad.pair],[1,1])
        with self.assertRaises(ValueError):
            pinhole(V,[0,1,2,3])
        for s in [2,3,4]:
            h=lanes(s)
            self.assertEqual(len(h),4*sum(s+l for l in range(1,s)))
    def test_unknown_registration(self):
        from .recovery import shifted_fourier_partner
        U=fourier((2,2))
        d=sp.diag(1,2,sp.I,3)
        shifted=sp.diag(sp.I,3,1,2)
        x=sp.Matrix([1,2+sp.I])
        S=[0,2]
        y=shifted_fourier_partner((2,2),S,x,(1,0))
        a=U.H*d*U[:,S]*x
        b=U.H*shifted*U[:,S]*y
        self.assertTrue(all(sp.simplify(abs(f)**2-abs(g)**2)==0 for f,g in zip(a,b)))
        self.assertNotEqual(x*x.H,y*y.H)

    def test_bad_input(self):
        for support in [[0,0],[2],[]]:
            with self.assertRaises(ValueError):
                analyze(2,support,F,Q,[1,1])
        with self.assertRaises(ValueError):
            analyze(2,[0,1],F,Q,[1.,1])
        with self.assertRaises(ValueError):
            analyze(2,[0],sp.eye(2),sp.eye(3),[1,1])
    def test_five_site_frontier(self):
        from .quotient import hilbert,FIVE_T
        for word,mode in [('0020222200202202','fresnel'),('3302332321121021',F)]:
            ph=roots(word)
            self.assertEqual(hilbert(16,5,ph,chirp=mode=='fresnel'),[1,9,45,65,45,9,1,0])
            self.assertTrue(analyze(16,range(5),mode,Q,plate(ph),solver=False).uniform)
        for n in range(16,26):
            self.assertEqual(hilbert(n,5,list(map(rational,FIVE_T[:n])))[-1],0)
        for n in (23,24):
            self.assertEqual(hilbert(n,6,list(map(rational,FIVE_T[:n])))[-1],0)

    def test_generic_split_certificate(self):
        for s,w in [(3,'102033'),(4,'10203333'),(5,'1020333310'),(6,'120220220321'),(7,'21300311221303'),(8,'1130211222102212')]:
            self.assertTrue(split_fiber(2*s,s,roots(w)))
        self.assertFalse(split_fiber(4,2,roots('0123')))

if __name__=='__main__':
    unittest.main()
