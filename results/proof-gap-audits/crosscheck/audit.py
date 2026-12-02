"""Independent finite checks. Run from any directory using python3 -B."""
from itertools import product, combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from random import Random
import re
import sys
import sympy as S


def intervals(n):
    return range(-(n//2),(n+1)//2)


def spatial(n, a, b, long=0):
    p = 2*n-1
    domain = list(product(intervals(n), repeat=3))
    axis = [i for i in range(3) if i != long]
    cache = {}
    def D(t):
        if t not in cache:
            cache[t] = S.expand_trig(1+2*sum(S.cos(2*S.pi*j*t/p)
                                              for j in range(1,n)))/p
        return cache[t]
    return S.Matrix([[D(u+a*t[long]-t[axis[0]]) * D(v+b*t[long]-t[axis[1]])
                      for t in domain] for u,v in product(intervals(p),repeat=2)])


def support(values):
    coords = list(product(intervals(3),repeat=2))
    pts = [q for q,v in zip(coords,values) if S.expand(v)!=0]
    return any(S.det(S.Matrix([[1,*q] for q in tri])) for tri in combinations(pts,3))


def ct():
    half = S.Rational(1,2)
    # Direct, characteristic-zero detector: n=3 half-grid entries lie in Q(sqrt(5)).
    mats = [spatial(3,-half,b) for b in (-half,0)]
    assert mats[0].col_join(mats[1]).to_DM(extension=True).rank()==27
    for a,b in [(1,half),(half,half/2)]:
        P,Q,R = spatial(2,0,0),spatial(2,a,b),spatial(2,0,0,1)
        ax = P.col_join(R)
        if a==1:
            f=S.Matrix([-4,-1,2,0,2,0,-1,2])
            g=S.Matrix([0,-1,-2,0,-2,0,3,2])
        else:
            # Derive the invisible components from the actual spatial matrices.
            U = Q.to_DM(extension=True).nullspace().to_Matrix()[0,:].T
            H = sum(ax.nullspace(),S.zeros(8,1))
            root=S.sqrt(3)-1
            printed_U=S.Matrix([2,2*root,1,root,-root,-1,-2*root,-2])
            printed_H=S.Matrix([1,0,-1,0,-1,0,1,0])
            assert all(S.simplify(v)==0 for v in Q*printed_U)
            assert ax*printed_H==S.zeros(18,1)
            assert all(support(M*(printed_U+printed_H)) for M in (P,Q,R))
            f,g=U+H,U-H
        assert all(S.simplify(v)==0 for v in ax*(f-g))
        assert all(S.simplify(v)==0 for v in Q*(f+g))
        assert all(support(M*f) for M in (P,Q,R))
        assert any(S.simplify(v)!=0 for v in (P-Q)*g)
        assert any(S.simplify(v)!=0 for v in Q*(f-g))
        assert f.row_join(g).to_DM(extension=True).rank()==2
        assert all((a*j+b*k)%3!=0 for j,k in product(intervals(3),repeat=2) if j or k)
    bins=sorted([(a*j,j) for a in (1,3) for j in (-2,-1,1,2)]+[(0,0)])
    assert len(set(j for _,j in bins[:3]))<3
    # One input with a provable cropped/full DC mismatch.
    col=spatial(2,half,half)[:,3]
    assert sum(col)==1 and sum(col[i] for i in [0,1,3,4])==S.Rational(1,9)
    # Changing wrap to a half-period is visible at the central intercept.
    for axis in range(3):
        M=spatial(3,half,0,axis)
        response=M[:,13]
        assert list(response)==[int(i==12) for i in range(25)]
        assert all(S.exp(2*S.pi*S.I*t)==1 for t in response)
        assert S.exp(S.pi*S.I*response[12])==-1


def axial():
    coords=list(product(intervals(3),repeat=2))
    A={p: (2 if p[1]==0 and p[0]!=0 else int(p[0]==0)) for p in coords}
    B={p:v+(p[0] if p[1]==0 else 0) for p,v in A.items()}
    def twin(F,mask):
        return {(u,z): S.conjugate(F[-u,-z]*mask[-u,-z])/mask[u,z] for u,z in coords}
    def rows(F):
        return [sum(F[u,z] for u in intervals(3)) for z in intervals(3)]
    def autocorr(F, mask):
        return [sum(mask[u,z]*F[u,z]*S.conjugate(mask[u+i,z+j]*F[u+i,z+j])
                    for u,z in coords if (u+i,z+j) in F)
                for i,j in product(range(-2,3),repeat=2)]
    assert sum(rows(A))==7 and rows(A)==rows(B)
    rational_units=[S.I**i*(3+4*S.I)/5 for i in range(4)]+[S.Integer(1),-S.I]
    rng=Random(518)
    for r in range(5):
        mask={q:rng.choice(rational_units) for q in coords}
        U,V=twin(A,mask),twin(B,mask)
        assert all(S.simplify(i-j)==0 for i,j in zip(rows(U),rows(V)))
        vol={(x,y,z):(V[x,z]+U[y,z])/3-rows(U)[z+1]/9
             for x,y,z in product(intervals(3), repeat=3)}
        for u,z in coords:
            assert S.simplify(sum(vol[t,u,z] for t in intervals(3))-U[u,z])==0
            assert S.simplify(sum(vol[u,t,z] for t in intervals(3))-V[u,z])==0
        assert abs(V[-1,0])==3 and abs(B[-1,0])==1
        for F,G in [(A,U),(B,V)]:
            assert all(S.simplify(i-j)==0 for i,j in zip(autocorr(F,mask),autocorr(G,mask)))
    # Build the universal difference constraints by (fiber, unordered mask pair).
    for n in (3,5,7):
        coords=list(product(intervals(n),repeat=2))
        keys=[(z,tuple(sorted(((u,z),(-u,-z))))) for u,z in coords]
        M=S.Matrix([[int(key==k) for k in keys] for key in sorted(set(keys))])
        null=M.nullspace()
        assert len(null)==(n-1)//2
        for v in null:
            delta=dict(zip(coords,v))
            assert all(not val if z else val==-delta[-u,0] for (u,z),val in delta.items())
        bad=S.Matrix([u if z==1 else 0 for u,z in coords])
        assert M*bad!=S.zeros(M.rows,1)


def shells():
    # Normal forms modulo Q. A repeated x0 square is replaced by -sum_{j>0} xj^2.
    rng=Random(1301)
    for n,R,expected in [(3,4,(6,7)),(4,9,(12,16))]:
        def basis(l):
            return [m for m in combinations_with_replacement(range(n),l) if m.count(0)<2]
        mons=basis(3)
        def coeff():
            return rng.randrange(-4,5)
        def band(l):
            return [{m:coeff() for m in basis(l)} for _ in range(R)]
        A,B=band(1),band(2)
        def row(a,b):
            out=dict.fromkeys(mons,0)
            for i,x in a.items():
                for j,y in b.items():
                    m=tuple(sorted(i+j))
                    if m.count(0)<2:
                        out[m]+=x*y
                    else:
                        for k in range(1,n):
                            out[tuple(sorted((k,k,m[2])))]-=x*y
            return list(out.values())
        def ranks(A):
            rows=[row(a,b) for a,b in product(A,B)]
            return tuple(S.Matrix(r).to_DM().rank() for r in (rows[:R]+rows[R::R],rows))
        assert ranks(A)==expected
        assert ranks([A[0]]*R)[1]<expected[1]
    # Symbolic polynomial identity from values at degree+1 distinct integers.
    t=S.symbols('t')
    for n in (4,5,6,7):
        values=[]
        for k in range(n):
            L=k+2
            d=(n+1)//2
            M=comb(n+L-1,L)-comb(n+L-3,L-2)
            if n<=5:
                T=comb(L+d-3,d-2)+comb(L+d-4,d-2)+comb(L+n-d-2,n-d-1)
            else:
                T=2*comb(L+d-2,d-1)
            values.append((k,M-(L-1)*T))
        poly=S.Poly(S.interpolate(values,t),t)
        assert poly.TC()>0 and all(c>=0 for c in poly.all_coeffs())
        print('shell budget',n,poly.as_expr())


def reference():
    # This section ONLY compares the delivered interface with our own expectations.
    path=Path(__file__).resolve().parents[1]
    sys.path.insert(0,str(path))
    from reference.axis_scan import axis_scan, leading_blocks
    from reference.branches import axial_full_exception, lift_branch, exceptional
    from reference.exact_ct import rank, optimal_count
    from reference.shells import pairs
    coords=list(product(intervals(3),repeat=2))
    vox=list(product(intervals(3),repeat=3))
    joint=S.Matrix([[int((v[1-axis],v[2])==q) for v in vox]
                    for axis in (0,1) for q in coords])
    E=S.Matrix([4+u+z for u,z in coords])
    for fiber in (0,1):
        F=E+S.Matrix([u if z==fiber else 0 for u,z in coords])
        assert bool(exceptional(joint,coords,E,F))==(fiber==0)
    for n in range(2,81):
        D,angles=axis_scan(n)
        assert len(angles)==(n+2)//2 and max(abs(a) for a in angles)<D
        assert all(len(set(b))==n for b in leading_blocks(n))
    assert rank(2,3,[(0,0),(0,0)])==4
    assert optimal_count(23)==7
    A=dict.fromkeys(product(intervals(5),repeat=2),3+S.I)
    for z in (0,2):
        B=A.copy()
        B[-2,z]+=S.I
        B[2,z]-=S.I
        assert axial_full_exception(A,B)==(z==0)
    P=S.Matrix([[1,1],[1,-1]])
    assert P*lift_branch(P,S.Matrix([3]),S.Matrix([-1]))==S.Matrix([3,-1])
    P=S.Matrix([[1],[2]])
    assert lift_branch(P,S.Matrix([2]),S.Matrix([2])) is None
    # An exact unit entered in trig form exercises the equality normalizer.
    q=S.cos(S.pi/7)+S.I*S.sin(S.pi/7)
    assert S.trigsimp(q*S.conjugate(q))==1 or S.simplify(S.expand(q*S.conjugate(q)))==1
    fitted=lift_branch(S.Matrix([[1],[1]]),S.Matrix([1]),S.Matrix([q]))
    print('unnormalized trig-unit lift:',fitted)
    for n,l in [(3,11),(6,5),(8,4)]:
        assert len(pairs(n,l))==comb(n+l-1,l)-comb(n+l-3,l-2)
    # Check Lean's selected row arrays, literal orders and inverse summation bound.
    from sympy import n_order
    src=(path/'Check.lean').read_text()
    assert not re.search(r'\b(sorry|native_decide|axiom)\b',src)
    for n,q,root,d in [(2,7,3,2),(3,11,2,2),(4,29,4,2),(5,37,2,4),(6,89,9,4),(7,53,2,4)]:
        assert n_order(root,q)==(2*n-1)*d
        if n>=6:
            vals=list(map(int,re.search(rf'def selected{n} : Array Nat := #\[([\d,]+)\]',src)[1].split(',')))
            assert len(vals)==len(set(vals))==n**3 and max(vals)<(2 if n==6 else 3)*(2*n-1)**2
            assert n**3*(q-1)**2<2**22


def optics():
    # Colliding smooth compact perturbations have real-even Fourier envelope.
    a,b,c=S.symbols('a b c', real=True)
    def gap(ref):
        return S.expand_complex(abs(ref+S.I*b)**2-abs(ref-S.I*b)**2).simplify()
    assert gap(a)==0 and gap(a+S.I*c)==4*b*c
    # Distance in units of d; x in units sqrt(d/k). Waist envelope exp(-x^2).
    t=S.symbols("t",real=True)
    alpha=-1/(1+2*S.I*t)
    assert S.simplify(S.diff(alpha,t)-2*S.I*alpha**2)==0
    det=S.Rational(1,2)
    assert S.expand_complex(alpha.subs(t,det))==(-1+S.I)/2
    assert S.expand_complex(alpha.subs(t,-det))==(-1-S.I)/2
    width_sq=-1/S.re(alpha)  # proportional to the squared intensity radius
    assert S.diff(width_sq,t).subs(t,det)>0
    assert S.im(alpha.subs(t,1))!=det


if __name__=='__main__':
    for test in (ct,axial,shells,optics,reference):
        test()
        print(test.__name__, 'passed', flush=True)
