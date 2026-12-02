"""Exact labelled data, open-branch certificates, and enlarged symmetry checks."""
from itertools import product
import sympy as s


def grid(ns):
    return list(product(*(range(n) for n in ns)))


def add(ns, a, b, sign=1):
    return tuple((u + sign*v) % n for u,v,n in zip(a,b,ns))


def corr(ns,x):
    return [sum(v*s.conjugate(x.get(add(ns,j,h),0)) for j,v in x.items()).expand()
            for h in grid(ns)]


def D(ns,x):
    return len({min(add(ns,a,b,-1),add(ns,b,a,-1)) for a in x for b in x})


def affine(ns,x,y,weighted=False):
    """All generator images of admissible order, then all possible translations.
    Return the number of maps carrying the source mask onto the target mask."""
    pts=grid(ns)
    opts=[[v for v in pts if all(n*a%m==0 for a,m in zip(v,ns))] for n in ns]
    count=0
    start=next(iter(x))
    for cols in product(*opts):
        def linear(g):
            return tuple(sum(t*v[j] for t,v in zip(g,cols))%m for j,m in enumerate(ns))
        # In dimension two over a field use determinant and collinearity invariants
        # instead for the large punctured examples (see below).
        if len({linear(g) for g in pts})!=len(pts):
            continue
        for target in y:
            shift=add(ns,target,linear(start),-1)
            if all((y.get(add(ns,shift,linear(g)))==v if weighted else
                    add(ns,shift,linear(g)) in y) for g,v in x.items()):
                count+=1
    return count


def check(ns,x,y,k,d):
    assert len(x)==len(y)==k and D(ns,x)==D(ns,y)==d>k
    assert corr(ns,x)==corr(ns,y)
    return any({add(ns,t,tuple(sign*u for u in a)) for a in x}==y.keys()
               for t in grid(ns) for sign in (1,-1))


def signal(ns,vals):
    return {j:s.sympify(v) for j,v in zip(grid(ns),vals) if v}


def five():
    ns=(2,4)
    x=signal(ns,[7,7,3,5,10])
    y=signal(ns,[10,7,0,5,7,0,3])
    assert not check(ns,x,y,5,6)
    print("five affine mask and weighted maps",affine(ns,x,y),affine(ns,x,y,True))
    # Another exact positive point on the branch has distinct weight multisets.
    xx=signal(ns,[280,275,120,205,440])
    yy=signal(ns,[400,331,0,149,308,0,132])
    assert not check(ns,xx,yy,5,6) and not affine(ns,xx,yy,True)
    # Positive symbolic branch. Set the last odd-pair difference to E and
    # substitute its square determined by energy after matching the mixed term.
    A,B,a,b,c,E=s.symbols('A B a b c E',real=True,nonzero=True)
    f=a*c/A
    u=signal(ns,[(A+a)/2,(B+b)/2,(A-a)/2,(B-b)/2,c])
    v=signal(ns,[A,(B+E)/2,0,(B-E)/2,(c+f)/2,0,(c-f)/2])
    for left,right in zip(corr(ns,u),corr(ns,v)):
        assert s.cancel((left-right).subs(E**2,a*a+b*b+c*c-A*A-f*f))==0
    # The complex real-coordinate Jacobian of the actual eight lag outputs.
    for mask in (x,y):
        a=s.symbols('a:5',real=True); b=s.symbols('b:5',real=True)
        z=dict(zip(mask,[i+s.I*j for i,j in zip(a,b)]))
        seed={(0,0):3+s.I,(0,1):5+2*s.I,(0,3):9+10*s.I,(1,0):11+17*s.I}
        at={t:w for j,i,q in zip(mask,a,b)
            for t,w in zip((i,q),s.sympify(seed.get(j,0)).as_real_imag())}
        mat=s.Matrix([part for val in corr(ns,z) for part in val.as_real_imag()])
        assert mat.jacobian(a+b).subs(at).rank()==8
    y[(0,0)]+=1
    assert corr(ns,x)!=corr(ns,y)


def full():
    ns=(5,5)
    z=s.Symbol('z')
    A=sum((2**i)*z**i for i in range(5))
    B=2+3*z
    C=3+2*z
    F=z**5-1
    U=s.rem(C*s.invert(B,F,z),F,z).expand()
    rev=lambda q:s.rem(q.subs(z,z**4),F,z)
    assert s.rem(U*rev(U)-1,F,z)==0
    # Symbolic unit identity before division, including conjugation.
    a,b,c,d=s.symbols('a b c d')  # a,b and their independent conjugates c,d
    assert s.rem((d+c*z)*rev(b+a*z)-(a+b*z)*rev(c+d*z),F,z)==0
    x=signal(ns,[A.coeff(z,i) for i in range(5)]+[2,3])
    out=s.rem(A*U,F,z).expand()
    y=signal(ns,[out.coeff(z,i) for i in range(5)]+[3,2])
    assert check(ns,x,y,7,8)
    assert sorted(abs(i) for i in x.values())!=sorted(abs(i) for i in y.values())
    print("full line multiplier",U)


def holes(p):
    ns=(p,p)
    x={(r,j):s.Integer(1+(j==d)) for r,d in [(0,1),(1,2),(3,3)] for j in range(1,p)}
    y={(r,j):2-x.get((r,j),0) for r in [0,1,3] for j in range(p)
       if x.get((r,j),0)!=2}
    assert not check(ns,x,y,3*p-3,(7*p+1)//2)
    # An affine map must permute the only lines with >3 points. The missing
    # points on those lines switch from collinear to noncollinear.
    assert (1*2-3*1)%p!=0
    # Derivatives at the target holes up to invertible column scalings, in
    # Q[z]/Phi_p. Opposite and common phase perturbations give the two blocks.
    z=s.Symbol('z')
    for sign in (1,-1):
        M=s.Matrix(3,3,lambda i,j:z**(((i+1)*(j+1))%p)
                   +sign*z**((-(i+1)*(j+1))%p)-(1+sign))
        assert s.rem(M.det(),s.cyclotomic_poly(p,z),z)!=0
    print("hole Jacobians nonsingular",p)


def klein():
    ns=(2,2)
    x=signal(ns,[1,2*s.I,3+4*s.I])
    y=signal(ns,[3,2*s.I,1+4*s.I])
    assert check(ns,x,y,3,4)
    assert {abs(w)**2 for w in x.values()}!={abs(w)**2 for w in y.values()}
    t=s.symbols('t:6',real=True)
    z=dict(zip(x,[a+s.I*b for a,b in zip(t[::2],t[1::2])]))
    assert s.Matrix(corr(ns,z)).jacobian(t).subs(dict(zip(t,[1,0,0,2,3,4]))).rank()==4


if __name__=='__main__':
    five()
    full()
    for p in (7,11):
        holes(p)
    klein()
