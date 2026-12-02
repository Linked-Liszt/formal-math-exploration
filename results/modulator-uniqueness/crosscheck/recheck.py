"""Independent checks. Run under capped.sh in the project tools environment."""
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

from flint import nmod_mat
import sympy as sp

# Use a different residue characteristic and retain the input chirp explicitly.
p = next(k for k in range(1_000_321, 1_200_000, 480) if sp.isprime(k))
generator = int(sp.primitive_root(p))


def root(order):
    assert (p-1) % order == 0
    return pow(generator, (p-1)//order, p)


def frame(n, s, d, sign, fresnel):
    w = root(2*n)
    def entry(j, k):
        def exponent(t):
            first = (t-k)**2 if fresnel else -2*t*k
            return sign*(2*j*t + first)
        return sum(pow(d[t], sign, p)*pow(w, exponent(t), p)
                   for t in range(n))*pow(n, -1, p) % p
    return [[entry(j,k) for k in range(s)] for j in range(n)]


def lift(A, B):
    return nmod_mat([[a*b % p for a,b in product(u,v)] for u,v in zip(A,B)], p)


def uniform(word, s, control=False):
    n = len(word)
    d = [pow(root(4),int(c),p) for c in word]
    L = lift(frame(n,s,d,1,True), frame(n,s,d,-1,True))
    basis, k = L.nullspace()
    assert L*basis == nmod_mat(n, basis.ncols(), p)
    if control:
        # The difference of the first two unit spikes must belong to the kernel.
        assert all(L[j,0] == L[j,s+1] for j in range(n))
        # Restrict to the actual line spanned by this rank-two matrix.
        entries = ['x0' if i==0 else '-x0' if i==s+1 else '0' for i in range(s*s)]
        names = ['x0']
    else:
        assert L.rank() == n
        names = ['x'+str(j) for j in range(k)]
        entries = ['+'.join(f'{basis[i,j]}*{name}' for j,name in enumerate(names))
                   for i in range(s*s)]
    code = f'ring r={p},({",".join(names)}),dp;\nmatrix H[{s}][{s}]={",".join(entries)};\n'
    code += 'ideal G=std(minor(H,3)); dim(G); vdim(G);\n'
    out = subprocess.run(['Singular','-q'],input=code,text=True,capture_output=True,check=True)
    dim, length = map(int,out.stdout.split())
    print('Fresnel',word,'rank',L.rank(),'parameters tested',len(names),'dim/length',dim,length)
    assert (dim,length) == ((1,-1) if control else (0,20 if s==4 else 175))


def generic(s):
    n = 2*s
    # Exact rational unit phases (1+it)/(1-it), t=(j+2)^3.
    ii = root(4)
    d = [(1+ii*t)*pow(1-ii*t,-1,p)%p for t in ((j+2)**3 for j in range(n))]
    A,B = [frame(n,s,d,sign,False) for sign in (1,-1)]
    # Derivative after complexification at a point on the actual real form.
    x = [2+j+(1+j*j)*ii for j in range(s)]
    y = [2+j-(1+j*j)*ii for j in range(s)]
    jac = []
    for a,b in zip(A,B):
        ax,by = sum(t*z for t,z in zip(a,x)),sum(t*z for t,z in zip(b,y))
        jac.append([v*by%p for v in a]+[v*ax%p for v in b])
    rank = nmod_mat(jac,p).rank()
    assert rank == 2*s-1
    # Orient minors by appending the two reserved rows last.
    a,b = s-1,s
    zeros = set(range(n))-{a,b}
    def minors(rows):
        table = {J:int(nmod_mat([rows[i] for i in J],p).det())
                 for J in combinations(range(n),s)}
        assert all(table.values())
        def ev(U,j):
            return (-1)**sum(i>j for i in U)*table[tuple(sorted((*U,j)))]
        return ev
    left,right = minors(A),minors(B)
    ratios = []
    for U in combinations(sorted(zeros),s-1):
        V = zeros-set(U)
        den = left(U,b)*right(V,b)
        ratios.append(left(U,a)*right(V,a)*pow(den,-1,p)%p)
    count = ratios.count(ratios[0])
    print('s,n,Jacobian rank,partitions,distinguished multiplicity',s,n,rank,len(ratios),count)
    assert count==1


def corner():
    a,b,c,d=sp.symbols('a b c d',nonzero=True)
    mask=(a,b,c,d)
    f=(1,3,4,2)
    g=(2,4*a*d/(b*c),3*a*d/(b*c),1)
    sites=list(product(range(2),repeat=2))
    inv={z:1/z for z in mask}
    def corr(obj,lag):
        field={pos:z*v for pos,z,v in zip(sites,mask,obj)}
        return sum(z*field.get(tuple(t-h for t,h in zip(pos,lag)),sp.S.Zero).subs(inv,simultaneous=True)
                   for pos,z in field.items())
    # Optional phase on the last corner makes the sector tight at both ends.
    h=sp.Symbol('h',nonzero=True)
    inv[h]=1/h
    for phase in (sp.S.One,h):
        obj=(*f[:3],2*phase)
        twin=(g[0],g[1]*phase,g[2]*phase,phase)
        for lag in product(range(-1,2),repeat=2):
            assert sp.cancel(corr(obj,lag)-corr(twin,lag))==0
    assert g[0]*f[3]!=g[3]*f[0]
    print('9 aperiodic autocorrelation coefficients agree identically; corners inequivalent')


def software():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from reference.recovery import analyze,partner,shifted_fourier_partner
    I=sp.eye(3)
    Q=sp.Matrix([[1,0,0],[0,0,1],[1,0,1],[1,0,sp.I],[2,0,2]])
    for mat,good in [(Q,True),(Q[[0,1,2,4],:],False)]:
        verdict=analyze(3,[2,0],I,mat,[1,1,1])
        assert verdict.uniform is good and verdict.generic is good
        if not good:
            x,y=verdict.pair
            A=mat[:,[2,0]]
            assert x*x.H!=y*y.H and all(sp.simplify(abs(u)**2-abs(v)**2)==0 for u,v in zip(A*x,A*y))
    assert partner(3,[2,0],I,Q,[1,1,1],[1+sp.I,-2])[0] is True
    # Label-wise comparison in a nontrivial shifted plate fiber, using our own matrices.
    F=sp.Matrix([[sp.I**(-j*k)/2 for k in range(4)] for j in range(4)])
    mask=[1,-1,sp.I,1]
    x=sp.Matrix([2,1-sp.I])
    y=shifted_fourier_partner(4,[1,3],x,1)
    u=F.H*sp.diag(*mask)*F[:,[1,3]]*x
    v=F.H*sp.diag(mask[-1],*mask[:-1])*F[:,[1,3]]*y
    assert all(sp.simplify(abs(j)**2-abs(k)**2)==0 for j,k in zip(u,v)) and x*x.H!=y*y.H
    print('reference decisions, exact partner and shift checks passed')
    z=sp.Symbol('z')
    for t in (sp.cos(2*sp.pi/7),sp.CRootOf(z**3-z-1,0)):
        try:
            assert partner(1,[0],sp.eye(1),sp.eye(1),[t],[1])==(True,None)
        except NameError as exc:
            print('algebraic input defect:',t,exc)
    try:
        assert partner(1,[0],'fourier','inverse_fourier',[sp.exp(2*sp.pi*sp.I/7)],[1])==(True,None)
    except NameError as exc:
        print('unit phase input defect:',exc)
    # Compare generators only after completing the independent checks.
    from reference.certificates import factors,roots
    global p,generator
    saved=p,generator
    for word,s in [('002022220020',4),('0020222200202202',5)]:
        n=len(word)
        p,A,B=factors(n,s,roots(word),chirp=True)
        generator=int(sp.primitive_root(p))
        d=[pow(root(4),int(c),p) for c in word]
        for sign,old in [(1,A),(-1,B)]:
            new=frame(n,s,d,sign,True)
            assert all((n*new[j][k]-old[j][k]*pow(root(2*n),sign*k*k,p))%p==0
                       for j in range(n) for k in range(s))
        print('entrywise generator agreement with input chirp and normalization',n,p)
    p,generator=saved


if __name__=='__main__':
    print('prime',p)
    corner()
    uniform('002022220020',4)
    uniform('0020222200202202',5)
    uniform('0'*12,4,control=True)
    for s in range(3,7):
        generic(s)
    software()
