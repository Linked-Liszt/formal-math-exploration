import unittest
from itertools import combinations, product
import sympy as sp
from scan import generic, uniform

I = sp.I
W = (1,1-I,2+I,-I,-1-2*I,1+2*I,2-3*I,3+I)


def equal_data(w,t,x,y):
    """Exact evaluation of independently expanded intensities at each native root."""
    n = len(w)
    z = sp.Symbol("z")
    phi = sp.cyclotomic_poly(n,z)
    for s in t:
        a,b = [[sp.expand(u[j]*sp.conjugate(w[(j-s)%n])) for j in range(n)] for u in (x,y)]
        for k in range(n):
            p = sum((a[j]*sp.conjugate(a[l])-b[j]*sp.conjugate(b[l]))*z**((k*(l-j))%n)
                    for j,l in product(range(n),repeat=2))
            if sp.rem(sp.expand(p),phi,z).expand()!=0:
                return False
    return True


class ScanTests(unittest.TestCase):
    def collision(self,w,t,result):
        self.assertEqual(result.status,"no")
        x,y = result.pair
        self.assertTrue(equal_data(w,t,x,y))
        self.assertTrue(any(sp.expand(x[i]*sp.conjugate(x[j])-y[i]*sp.conjugate(y[j]))!=0
                            for i,j in product(range(len(w)),repeat=2)))

    def test_designs(self):
        for w,t in [((1,),(0,)),((1,1+I),(0,1)),(W[:3],range(3)),
                    ((1,1,-I,1-I),range(3)),(W[:5],range(4)),(W[:6],range(4)),
                    (W[:7],range(4)),(W,range(5)),(W,(0,1,4,5))]:
            self.assertEqual(uniform(len(w),w,t).status,"yes")

    def test_uniform_failures(self):
        for w,t in [(W,range(0,8,2)),(W,(1,3,7)),(W,(2,)),((0,1,0),()),
                    ((1,2,3,4),range(4)),((1,I,1),range(3)),
                    ((1,1,1,0,0,0,0),(0,2,4)),((0,0,0),range(3)),
                    ((1,2,0,0,0,0),(0,3))]:
            self.collision(w,t,uniform(len(w),w,t))
        self.assertFalse(equal_data(W,(0,1,4,5),(1,)*8,(1,)*7+(2,)))

    def test_generic_gaps(self):
        w = (1,1,1,0,0,0,0)
        self.assertEqual(generic(7,w,(0,2,4)).status,"yes")
        for t in [(0,3),(0,1),()]:
            self.collision(w,t,generic(7,w,t))
        w = (1,0,0,0,0,1,1)
        self.assertEqual(generic(7,w,(-1,1,3)).status,"yes")
        w = (1,2,3,0,0,0,0,0)
        self.collision(w,(0,3,6),generic(8,w,(0,3,6)))

    def test_cycle_decoder(self):
        from two_scan import BETA, design, object_from_spectrum, spectra
        def measurements(y):
            return (tuple(sp.expand_complex(sp.Abs(v)**2) for v in y),
                    tuple(sp.expand_complex(sp.Abs(v+BETA*y[k-1])**2) for k,v in enumerate(y)))
        for y,count in [((1,1+I,3-2*I,4+I,2-5*I),1),((1,2,0,0),2),
                        ((0,1,0,1),2),((1,1,BETA**2,3),2),((0,0,0),1),((0,1,0),1),((1,I),1)]:
            a,b = measurements(y)
            answers = spectra(a,b)
            self.assertEqual(len(answers),count)
            for v in answers:
                actual = measurements(v)
                self.assertTrue(all(sp.simplify(j-k)==0 for row,orig in zip(actual,(a,b))
                                    for j,k in zip(row,orig)))
            if count==2:
                u,v = answers
                self.assertTrue(any(sp.simplify(u[i]*sp.conjugate(u[j])-v[i]*sp.conjugate(v[j]))!=0
                                    for i,j in product(range(len(y)),repeat=2)))
        # Forward diffraction with the actual complex window and both positions.
        # Use high precision only for this independent physical simulation.
        import mpmath as mp
        with mp.workdps(70):
            n,t = 5,2
            w,scale = design(n,t)
            y = (1,1+I,3-2*I,4+I,2-5*I)
            def mpz(v):
                re,im = sp.N(v,75).as_real_imag()
                return mp.mpc(str(re),str(im))
            x = [mpz(v) for v in object_from_spectrum(y,w)]
            ww = [mpz(v) for v in w]
            a,b = measurements(y)
            for s,expected,mult in [(0,a,1),(t,b,mpz(scale))]:
                for k in range(n):
                    amp = sum(x[j]*mp.conj(ww[(j-s)%n])*mp.expj(-2*mp.pi*k*j/n) for j in range(n))
                    self.assertLess(abs(abs(amp)**2-mult*mpz(expected[k])),mp.mpf('1e-60'))
        with self.assertRaises(ValueError):
            spectra([1,1,1],[1000,1,1])

    def test_two_scans(self):
        for n in range(2,13):
            m = n//2
            w = (1,)*m + (1+I,) + (0,)*(n-m-1)
            self.assertEqual(generic(n,w,(0,m)).status,"yes")
        w = (1,2,1+I,0,0,1)  # interval starts at 5; endpoints have unequal moduli
        self.assertEqual(generic(6,w,(1,4)).status,"yes")
        for w in [(1,2,I,1,0,0),(1,2,3,2,0,0),(1,2,3,2*I,0,0)]:
            self.collision(w,(1,4),generic(6,w,(1,4)))
        # All 8 spectral factors on each of two length-four patches. Include
        # every conjugate reciprocal flip of their independently chosen roots.
        def candidates(c,slopes):
            out = []
            for flags in product(range(2),repeat=len(slopes)):
                co = [c]
                for f,b in zip(flags,slopes):
                    a,b = (sp.conjugate(b),1) if f else (1,b)
                    co = [sp.expand(a*u+b*v) for u,v in zip(co+[0],[0]+co)]
                out.append(co)
            return out
        left = candidates(1,(3,5,7))
        right = candidates(105/(1-I),(11,13,-2*I/15015))
        self.assertEqual(right[0][-1],1-I)
        self.assertEqual([(i,j) for i,a in enumerate(left) for j,b in enumerate(right)
                          if sp.Abs(a[0]) == sp.Abs(b[-1]/(1-I))],[(0,0)])
        for patch in (left,right):
            for candidate in patch:
                self.assertTrue(equal_data((1,)*6,(0,),tuple(patch[0])+(0,0),
                                           tuple(candidate)+(0,0)))

    def test_order_three(self):
        w = (1,2,3)
        result = uniform(3,w,(0,1))
        self.assertIn("order-three",result.reason)
        self.collision(w,(0,1),result)
        self.collision(w,(0,),generic(3,w,(0,)))
        self.collision((1,I),(0,1),generic(2,(1,I),(0,1)))

    def test_root_flips(self):
        # Left and right endpoint moduli of every local spectral factor.
        factors = [((1,2),(1,3)),((2,3),(3,4)),((3,4),(4,5))]
        candidates = []
        for (a,b),(c,d) in factors:
            choices = [(p*r,p*s+q*r,q*s)
                       for p,q in [(a,b),(b,a)] for r,s in [(c,d),(d,c)]]
            for patch in choices:
                self.assertTrue(equal_data((1,1,1,0,0,0,0),[0],
                                           choices[0]+(0,)*4,patch+(0,)*4))
            candidates.append(choices)
        glued = [p for p in product(*candidates) if p[0][-1]==p[1][0] and p[1][-1]==p[2][0]]
        self.assertEqual(glued,[((1,5,6),(6,17,12),(12,31,20))])

    def test_orbits_and_holey_probe(self):
        long = W+(3+2*I,-2+I)
        for n,m in [(6,4),(7,4),(8,5),(9,5),(10,6)]:
            probe = W[:5]+(3+2*I,) if n==6 else long[:n]
            for t in combinations(range(n),m):
                self.assertEqual(uniform(n,probe,t).status,"yes")
        holey = (1,0,2,3,0,0,0,0,0)
        self.assertEqual(generic(9,holey,range(9)).status,"yes")
        # Overlap can occur only between holes: the actual lit sites matter.
        self.collision((1,0,1,0,0,0),range(6),generic(6,(1,0,1,0,0,0),range(6)))
        from importlib.util import find_spec
        if find_spec("flint") is not None:
            self.assertEqual(uniform(5,tuple(2*z for z in W[:5]),range(4),algebra=True).status,"yes")

    def test_detector_to_lag_convention(self):
        import mpmath as mp
        long = W+(3+2*I,-2+I)
        with mp.workdps(70):
            for n,t in [(7,(0,1,3,5)),(8,(0,1,4,5)),(9,(0,1,3,5,7)),(10,(0,1,3,5,6,8))]:
                w = long[:n]
                x = tuple(j+I*(j%3) if j!=2 else 0 for j in range(n))
                root = mp.expj(2*mp.pi/n)
                for s in t:
                    patch = [sp.expand(x[j]*sp.conjugate(w[(j-s)%n])) for j in range(n)]
                    values = [mp.mpc(int(sp.re(u)),int(sp.im(u))) for u in patch]
                    intensities = [abs(sum(u*root**(-j*k) for j,u in enumerate(values)))**2
                                   for k in range(n)]
                    for d in range(n):
                        exact = sp.expand(sum(patch[(j+d)%n]*sp.conjugate(patch[j]) for j in range(n)))
                        recovered = sum(v*root**(k*d) for k,v in enumerate(intensities))/n
                        self.assertLess(abs(recovered-mp.mpc(int(sp.re(exact)),int(sp.im(exact)))),
                                        mp.mpf('1e-60'))

    def test_parity_threshold(self):
        from three_site import nowhere_zero, recover
        for n in [6,10]:
            probe = (1,1+I,2-I)
            w = probe + (0,)*(n-3)
            x = tuple(sp.Integer(1+j)+I*j for j in range(n))
            for missing in [(),(0,),(3,),(1,3),(0,4),(1,3,5)]:
                t = sorted(set(range(n))-set(missing))
                result = nowhere_zero(n,probe,t)
                if len(missing)>1:
                    self.collision(w,t,result)
                    self.assertTrue(all(all(z!=0 for z in u) for u in result.pair))
                    continue
                self.assertEqual(result.status,"yes")
                def data(d):
                    return {s:sp.expand(sum(x[(s+j+d)%n]*sp.conjugate(x[(s+j)%n])*
                                sp.conjugate(w[j+d])*w[j] for j in range(3-d))) for s in t}
                y = recover(n,probe,t,data(1),data(2))
                self.assertTrue(all(sp.simplify(y[j]*sp.conjugate(y[0])-x[j]*sp.conjugate(x[0]))==0
                                    for j in range(n)))

    def test_unknown_and_invalid(self):
        self.assertEqual(uniform(8,W,(0,1,2)).status,"unknown")
        with self.assertRaises(ValueError):
            uniform(2,(1,0.1),[0])
        with self.assertRaises(ValueError):
            uniform(3,(1,1),[0])


if __name__ == "__main__":
    unittest.main()
