"""Recompute the finite certificates. Standard library, single process, <100 MB."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from random import Random
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from diagonal_boxes import check_boxes


def determinant(matrix):
    """Fraction-free elimination over the integers."""
    a = [row[:] for row in matrix]
    previous = sign = 1
    for i in range(len(a) - 1):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                num = a[i][i]*a[j][k] - a[j][i]*a[i][k]
                assert num % previous == 0
                a[j][k] = num // previous
        previous = a[i][i]
    return sign*a[-1][-1]


def samples(k, n, offset, order, modulus):
    """Sum unnormalized kernel powers in Z[z]/Phi_order; z primitive."""
    assert order % n == order % (4*k) == 0
    degree = len(modulus)-1
    powers = [[1] + [0]*(degree-1)]
    for _ in range(order):
        p = powers[-1]
        powers.append([a-p[-1]*b for a,b in zip([0]+p[:-1], modulus)])
    assert powers[-1] == powers[0]
    data = []
    for tick in range(n):
        exponents = [m*(tick*(order//n) - (4*j+offset)*(order//(4*k)))
                     for m in range(-k,k+1) for j in range(k)]
        data.append([sum(powers[e % order][i] for e in exponents) for i in range(degree)])
    return data


def fri():
    for k,n,q,pol in [(1,2,4,[1,0,1]), (2,4,8,[1,0,0,0,1]),
                      (1,3,12,[1,0,-1,0,1]),
                      (2,5,40,[1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,1])]:
        left,right = (samples(k,n,s,q,pol) for s in (1,-1))
        if n == 2*k:
            assert left == right == [[k]+[0]*(len(pol)-2)]*n
        else:
            assert left != right
    print("FRI: both critical twins equal, both extra-tick controls separated")


def lift(row):
    out = [x*x+y*y for x,y in row]
    for (a,b),(c,d) in combinations(row,2):
        out.extend((2*(a*c+b*d), 2*(a*d-b*c)))
    return out


def hdet(v):
    a,b,c,u,v,p,q,w,z = v
    return (a*b*c-a*(w*w+z*z)-b*(p*p+q*q)-c*(u*u+v*v)
            +2*((u*w-v*z)*p+(u*z+v*w)*q))


def phase():
    successes = []
    for seed in range(128):
        rng = Random(seed)
        alphabet = list(product(range(-1,2),repeat=2))
        rows = [[rng.choice(alphabet) for _ in range(3)] for _ in range(8)]
        a = list(map(lift,rows))
        ker = [(-1)**j*determinant([r[:j]+r[j+1:] for r in a]) for j in range(9)]
        if hdet(ker):
            divisor = gcd(*ker)
            ker = [k//divisor for k in ker]
            assert all(sum(x*y for x,y in zip(r,ker)) == 0 for r in a)
            successes.append((max(map(abs,ker)),seed,ker,hdet(ker),rows))
    assert successes
    best = min(successes)
    print("Phase: successes",len(successes),"of 128; max-entry, seed, H, det H, A:",best)
    assert len(successes) == 78 and best[:4] == (2,38,[2,-2,0,0,2,-2,1,1,0],12)
    bad = list(map(lift,best[-1]))
    bad[-1] = bad[0][:]
    assert all(determinant([r[:j]+r[j+1:] for r in bad])==0 for j in range(9))
    return best


def blind():
    a = [[1,t,t*t] for t in range(1,5)]
    for bands in (((0,1),(2,)), ((0,1,2),(3,)), ((0,1),(2,3))):
        z = [1+t for t in range(1,5)]
        solutions = []
        for i,j in combinations(range(3),2):
            ratio = [[z[b[0]]*a[k][c]-z[k]*a[b[0]][c] for c in (i,j)]
                     for b in bands for k in b[1:]]
            if len(ratio)==2 and determinant(ratio):
                continue
            h,k = ratio[0][1], -ratio[0][0]
            assert h*k and all(r*h+s*k==0 for r,s in ratio)
            gains = []
            for band in bands:
                ref = band[0]
                y = Q(z[ref],h*a[ref][i]+k*a[ref][j])
                assert y and all(y*(h*a[t][i]+k*a[t][j]) == z[t] for t in band)
                gains.append(y)
            solutions.append(((i,j),(h,k),gains))
        assert len(solutions) == (3 if sum(map(len,bands))==3 else 1)
        print("Blind:",bands,solutions)


def mod_rank(a, p):
    a = [r[:] for r in a]
    rank, minor = 0,1
    for c in range(len(a[0])):
        i = next((i for i in range(rank,len(a)) if a[i][c]%p),None)
        if i is None:
            continue
        if i != rank:
            a[i],a[rank] = a[rank],a[i]
            minor = -minor
        pivot = a[rank][c]
        minor = minor*pivot % p
        for j in range(rank+1,len(a)):
            factor = a[j][c]*pow(pivot,-1,p)%p
            if factor:
                a[j][c:] = [(x-factor*y)%p for x,y in zip(a[j][c:],a[rank][c:])]
        rank += 1
        if rank == len(a):
            break
    return rank,minor


def jac(n,l,seed,p=101):
    r = n-isqrt(n*(n-l))
    rng = Random(seed)
    u = [[int(i==k) for k in range(r)] if i<r else [rng.randrange(p) for _ in range(r)]
         for i in range(n)]
    v = [[rng.randrange(p) for _ in range(r)] for _ in range(n)]
    a = []
    for i,j in product(range(n),repeat=2):
        if (j-i)%n < n-l:
            continue
        row = [0]*((2*n-r)*r)
        if i >= r:
            row[(i-r)*r:(i-r+1)*r] = v[j]
        col = (n-r+j)*r
        row[col:col+r] = u[i]
        a.append(row)
    return a


def circulant():
    passes = 0
    for n in range(2,11):
        for l in range(1,n):
            count = 0
            for seed in range(32):
                rank,det = mod_rank(jac(n,l,seed),101)
                if rank == n*l:
                    if (n,l) == (9,5) and not count:
                        print("G(9,5): seed",seed,"det mod 101",det)
                    count += 1
                    if (n,l) != (9,5):
                        break
            assert count, (n,l)
            if (n,l) == (9,5):
                print("G(9,5): full rank",count,"of 32")
            passes += 1
    print("Circulant cases certified:",passes)


def diagonal_four():
    # Field Q[t]/(t²+7). Check the cross-multiplied Schur equations at both conjugates.
    def m(a,b):
        return (a[0]*b[0]-7*a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    def linear(c,b,x):
        return (c+b*x[0],b*x[1])
    for sign in (-1,1):
        x,y=(Q(9,4),Q(sign,4)),(Q(9,4),Q(-sign,4))
        zd,zn=linear(5,-2,x),linear(3,-1,x)
        wd,wn=linear(5,-1,x),linear(6,-2,x)
        assert zd != (0,0) and wd != (0,0)
        assert m(zn,linear(3,-1,y)) == m(zd,linear(Q(5,2),-1,y))
        assert m(wn,linear(Q(3,2),-1,y)) == m(wd,linear(2,-1,y))
    assert Q(9,2)**2-4*Q(11,2) == Q(-7,4)
    print("Four-by-four positive control: two conjugate roots, zero real")


def degrees():
    for k in (2,3):
        n = k*k
        terms = [(-1)**j*comb(n,j)*prod(Q(comb(n-j+i,k),comb(k+i,k)) for i in range(k))
                 for j in range(n+1)]
        assert sum(terms)==(2 if k==2 else 42)
        print("Aluffi degree:",n,sum(terms))


if __name__ == "__main__":
    fri()
    phase()
    blind()
    circulant()
    degrees()
    diagonal_four()
    assert check_boxes(Path(__file__).with_name("diagonal-fibre.json")) == 2
