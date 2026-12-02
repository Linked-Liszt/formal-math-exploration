"""Exact referee checks. Only the black-box decoder test uses the submitted code."""
import gzip
import json
import random
import subprocess
import sys
from itertools import combinations, product
from pathlib import Path

import sympy as s

DATA = Path(__file__).resolve().parents[1]
I = s.I
Q = s.Rational


def packed(poly):
    return s.Matrix([s.re(v) for v in poly] + [s.im(v) for v in poly])


def design(k):
    # Evaluate coefficient forms on pairs of real coordinate axes. This builds
    # the bilinear map first, with independent real coordinates for its output.
    n = 2*k
    length = n-1
    basis = []
    for i, j in product(range(n), repeat=2):
        coeff = [0]*length
        coeff[i%k + j%k] = I**(i//k + j//k)
        coeff[1] -= k*(i == j)
        basis.append(list(packed(coeff)))
    graph = s.Matrix(basis).T
    nodes = [s.S.One, -s.S.One, I, -I]
    nodes += [s.cancel((j+I)/(j-I)) for j in range(2, 2*k)]
    rows = []
    for node in nodes[:length]:
        weights = [s.cancel(((I-1)/k + int(h%k == 0))*node**(h-1))
                   for h in range(length)]
        rows.extend([list(packed([s.conjugate(g*w) for w in weights]))
                     for g in (1, I)])
    interpolation = s.Matrix(rows)
    assert interpolation.to_DM().rank() == 2*length
    forms = interpolation * graph / 2
    fam = [forms.row(j).reshape(n,n) for j in range(forms.rows)]
    for a in fam:
        assert all(v.is_Rational for v in a)
        assert a.T == a and a*a == a and a.to_DM().rank() == k
    if k == 3:
        assert interpolation.det() == -Q(524288,164025)
    return fam


def collision(fam):
    # a=c+d z² and b=i(c-d z²). Compute 4*a'Pb for each JSON matrix in
    # Re(c),Im(c),Re(d),Im(d), then impose the two complex square equations.
    t = (3+4*I)/5
    C = s.cancel(t / ((1-t**4)*(2+I)/3))
    D = s.cancel(t / ((1-t**4)*(-1+I)/3))
    u,v,w,h = s.symbols('u v w h', real=True)
    a = packed([u+I*v,0,w+I*h])
    b = packed([I*(u+I*v),0,-I*(w+I*h)])
    equations = [u*u-v*v-s.re(C), 2*u*v-s.im(C),
                 w*w-h*h-s.re(D), 2*w*h-s.im(D)]
    gb = s.groebner(equations,u,v,w,h,domain=s.QQ)
    delta = [gb.reduce((4*a.T*p*b)[0].expand())[1] for p in fam]
    assert delta == [0]*9+[-2]
    print('c², d² and energy differences:', C, D, delta)


def black_box(k, fam):
    sys.path.insert(0,str(DATA/'reference'))
    from retrieval import decode_projection_data
    rng = random.Random(451+k)
    def rational():
        return Q(rng.randrange(-9,10),rng.randrange(1,12))
    polynomials = [[rational()+I*rational() for _ in range(k)] for _ in range(4)]
    polynomials += [[0]*k, [0]*(k-1)+[-5*I/7], [-I, 3-I]+[0]*(k-2)]
    # A scalar multiple of (z-1+i)^(k-1).
    polynomials.append([s.expand((2-I)*s.binomial(k-1,j)*(-1+I)**(k-1-j))
                        for j in range(k)])
    for p in polynomials:
        x = packed(p)
        energies = [(x.T*a*x)[0] for a in fam]
        q = packed(decode_projection_data(fam, energies))
        assert q == x or q == -x, (k,p,q)
    print('dimension', 2*k, 'projectors', len(fam), 'decoder cases',len(polynomials))


def lift():
    # Independent Singular multiplication over Q. Compare reconstructed ideal
    # generators coefficient by coefficient, then multiply the archived lift.
    names = [[f'{group}{i}' for i in range(3)] for group in 'abcd']
    a,b,c,d = names
    inner = '+'.join(x+'*'+y for x,y in zip(a+b,d+c))
    generators = []
    for left,right in [(a,c),(b,d)]:
        for degree in range(5):
            conv = '+'.join(f'{left[j]}*{right[degree-j]}' for j in range(3)
                            if 0 <= degree-j < 3)
            generators.append(f'2*({conv})-3*({inner})' if degree==1 else conv)
    for left,right in [(a,b),(c,d)]:
        generators.append('+'.join(x+'*'+y for x,y in zip(left,right))+'-1')
    with gzip.open(DATA/'projection-lift.txt.gz','rt') as f:
        multipliers = f.read().splitlines()
    assert len(multipliers)==12
    original = (DATA/'projection.sing').read_text().split('if (defined')[0]
    cmd = [original, 'ideal F='+','.join(generators)+';', 'poly total=0;']
    for j,m in enumerate(multipliers,1):
        cmd += [f'F[{j}]==M[{j}];', f'total=total+F[{j}]*({m});']
    cmd += ['total;', 'total-F[1]==1;', 'quit;']
    out = subprocess.run(['Singular','-q'],input='\n'.join(cmd),text=True,
                         capture_output=True,check=True)
    assert out.stdout.split() == ['1']*13+['0'], out.stdout[:500]
    print('12 generators matched, dot product 1, unit perturbation rejected')


def pauli():
    # Construct the four-dimensional action on computational basis bits.
    def word(label):
        m = s.zeros(4)
        for j in range(4):
            out, phase = j, 1
            for op,bit in zip(label,(2,1)):
                if op in 'XY':
                    out ^= bit
                if op in 'YZ' and j & bit:
                    phase *= -1
                if op=='Y':
                    phase *= I
            m[out,j] = phase
        return m
    labels = json.loads((DATA/'pauli.json').read_text())
    measured = [word(w) for w in labels]
    omitted = [word(w) for w in ('XX','XY','XZ','YI','ZI')]
    basis = [s.eye(4)]+omitted+measured
    assert s.Matrix(16,16,lambda i,j:(basis[i]*basis[j]).trace()) == 4*s.eye(16)
    assert all(a*a==s.eye(4) and a.H==a for a in basis)
    assert all(a*b+b*a==s.zeros(4) for a,b in combinations(omitted,2))
    assert s.eye(4)+word('ZI') == s.diag(2,2,0,0)
    print('Pauli orthogonality, Clifford relations and semidefinite example passed')


if __name__ == '__main__':
    stored = [s.Matrix(m) for m in json.loads((DATA/'projections.json').read_text())]
    collision(stored)
    for k in range(2,7):
        family = design(k)
        if k==3:
            assert family == stored
        black_box(k, family)
    lift()
    pauli()
