"""Fourier coordinates of cyclic bispectrum, exact support, amplitude and phase fibres."""
from itertools import product
from math import gcd
from exact import rref
for n in range(5,16):
    for real in (False,True):
        for k in range(1,n):
            if real and not (n<=3*k and 2*k<=n-1):
                continue
            if not real and 2*k<n+1:
                continue
            def label(i):
                return min(i,n-i) if real else i
            def exponent(i):
                return i-n if real and i>k else i
            for dc in (False,True):
                S = {i for i in range(n) if 1<=label(i)<=k or (dc and i==0)}
                labels = sorted({label(i) for i in S})
                triples = [(a,b,(a+b)%n) for a,b in product(S,repeat=2)]
                active = [t for t in triples if t[2] in S]
                assert {i for t in active for i in t} == S
                assert set(range(n))-S <= {t[2] for t in triples}
                rows = [[sum(label(i)==j for i in t) for j in labels] for t in active]
                exception = (n,k,real,dc) == (8,3,True,False)
                assert len(rref(rows)[1]) == len(labels)-int(exception)
                for i in range(1,k):
                    assert (1,i,i+1) in active
                common = gcd(*(exponent(a)+exponent(b)-exponent(c) for a,b,c in active))
                assert common == n, (n,k,real,dc)
# Direct implementation of (II.1), independent of the Fourier-row computation.
x = (12,0,-4,0,-4,0,-4,0)
y = (17,0,-1,0,-15,0,-1,0)
def cubic(signal):
    return tuple(sum(v*signal[(i-a)%8]*signal[(i+b)%8] for i,v in enumerate(signal))
                 for a,b in product(range(8),repeat=2))
assert cubic(x) == cubic(y)
assert all(x[i:]+x[:i] != y for i in range(8))
assert cubic(x) != cubic((13,)+x[1:])
from fourier import cyclotomic, divmod_monic
def dft(signal,k):
    coeff = [0]*8
    for i,v in enumerate(signal):
        coeff[-i*k%8] += v
    return divmod_monic(coeff,cyclotomic(8))[1]
assert [dft(x,k)[0] for k in range(8)] == [0,16,16,16,0,16,16,16]
assert [dft(y,k)[0] for k in range(8)] == [0,32,4,32,0,32,4,32]
assert all(not any(dft(z,k)[1:]) for z in (x,y) for k in range(8))
print("II.1 FAIL only at real N=8 K=3 zero DC in N=5..15; all 64 third correlations agree.")

from random import Random
rng = Random(801)
for trial in range(8):
    z = [rng.randrange(-20,21) for _ in range(6)]
    z += [-sum(z[0::2]),-sum(z[1::2])]
    assert {j for j in range(8) if any(dft(z,j))} == {1,2,3,5,6,7}
    a = [8*v for v in z]
    b = [9*v-7*z[(i+4)%8] for i,v in enumerate(z)]
    assert cubic(a)==cubic(b) and sorted(a)!=sorted(b)
