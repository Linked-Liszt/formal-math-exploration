"""Independent algebra and finite classifications, including denominator checks."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
import sympy as sp
from geometry import check
from octagon import square


def octagons():
    u,v,w,z=sp.symbols('u v w z')
    def join(a,b):
        return a.cross(b)
    def pt(a,b):
        return sp.Matrix([a,b,1])
    origin,one=pt(0,0),pt(1,1)
    r,t=pt(u,v),pt(w,z)
    a=join(join(origin,r),join(one,t))
    b=join(join(origin,t),join(one,r))
    h=u*v*z-u*w*z+v*w*z-v*z-u*v*w+u*w
    k=u*z-v*w
    ell=(u-1)*(z-1)-(v-1)*(w-1)
    for x,y,q0,q1 in [(a,b,pt(w,v),pt(u,z)),(b,a,pt(u,z),pt(w,v))]:
        mixed=sp.Matrix([x[0]*y[2],y[1]*x[2],x[2]*y[2]])
        for center,p,cofactor in [(origin,q0,k),(one,q1,ell)]:
            ratio=sp.cancel(center.dot(join(p,mixed))/(h*cofactor))
            assert ratio in (1,-1)
    assert sp.solve(h,z)==[u*w*(v-1)/(u*v-u*w+v*w-v)]
    # Sample the actual chart function; classify its rational candidates
    # using our geometry checker (including all source lines and rays).
    S=[(0,0),(0,1),(1,0),(1,1)]
    accepted=rejected=singular=0
    for U,V,W in product([F(i,2) for i in range(-5,8)]+[F(2,3)],repeat=3):
        try: red,blue=square(U,V,W)
        except ZeroDivisionError:
            singular+=1
            continue
        den=lcm(*(x.denominator for p in red+blue for x in p))
        def scale(g): return [(int(x*den),int(y*den)) for x,y in g]
        try: check(dict(sources=scale(S),red=scale(red),blue=scale(blue)))
        except AssertionError: rejected+=1
        else: accepted+=1
    assert accepted and rejected and singular
    print('octagon samples accepted, rejected, singular',accepted,rejected,singular)


def normalized():
    inf=None
    def bracket(a,b):
        if a is None: return 1
        if b is None: return -1
        return a-b
    def cr(a,b,c,d):
        return F(bracket(a,c)*bracket(b,d),bracket(b,c)*bracket(a,d))
    def normalize(S,abc):
        return frozenset(cr(*abc,x) for x in S if x not in abc)
    alphabet={cr(*p) for x in (2,3,4) for p in permutations([inf,0,1,x])}
    H=[inf,-3,-1,0,1,3]
    images={normalize(H,p) for p in permutations(H,3)}
    assert len(images)==10
    for n,expected in enumerate([15,30,10,0],1):
        extras=[frozenset(e) for e in combinations(alphabet,n)
                if all(cr(*q) in alphabet for q in combinations((inf,0,1)+e,4))]
        assert len(extras)==expected and all(any(e<=g for g in images) for e in extras)
    print('compatible extensions 15,30,10,0')
    for h,subsets in [(4,[range(4)]),(6,combinations(range(6),4)),(12,[(0,3,1,10),(0,9,4,1)])]:
        # Nonzero at one primitive root in F_97 proves nonzero at a
        # complex primitive root, by reduction of the cyclotomic ring.
        root=pow(5,96//h,97)
        assert [i for i in range(1,h+1) if pow(root,i,97)==1]==[h]
        for S in subsets:
            for k in range(2,h,2):
                assert sp.Matrix([[pow(root,s*j,97) for j in (0,1,k,k+1)] for s in S]).det()%97
    print('41 mode determinants nonzero mod 97')


def elliptic():
    # Complete the square to yprime^2=x^3+b*x^2+c*x+d.
    a,aa,t=F(359,320),F(663,6400),F(663,6400)
    b,c,d=aa+a*a/4,a*t/2,t*t/4
    X=sp.symbols('X')
    cubic=X**3+b*X**2+c*X+d
    print('square completion',sp.factor(cubic))
    disc=F(sp.discriminant(cubic,X))
    def mod(x): return x.numerator*pow(x.denominator,-1,23)%23
    assert mod(disc)
    def lift(x,y): return x,y+(a*x+t)/2
    A=lift(F(-663,4900),F(33813,1372000))
    T=lift(0,0)
    def add(p,q):
        if p is None: return q
        if q is None: return p
        x,y=p
        xx,yy=q
        if x==xx and y==-yy: return None
        slope=(3*x*x+2*b*x+c)/(2*y) if p==q else (yy-y)/(xx-x)
        nx=slope*slope-x-xx-b
        return nx,slope*(x-nx)-y
    for point in [A,T]:
        x,y=point
        assert y*y==x**3+b*x*x+c*x+d
        steps=[None]
        for i in range(12): steps.append(add(steps[-1],point))
        if point==T: assert len(set(steps[:12]))==12 and steps[-1] is None
        else:
            x,y=steps[-1]
            assert (mod(x),mod(y-(a*x+t)/2))==(7,21)
    print('exact T order 12; good reduction, 12A=(7,21) mod 23')


if __name__=='__main__':
    elliptic()
    octagons()
    normalized()
