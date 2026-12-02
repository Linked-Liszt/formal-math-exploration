"""Independent polarisation and exact real checks for the six exceptional classes."""
from fractions import Fraction as Q
from itertools import combinations, product
from fibre import correlation


def embed(n,s,weights):
    v = [0]*n
    for j,t in zip(s,weights):
        v[j] = t
    return tuple(v)


def check(x,y):
    assert correlation(x)==correlation(y)
    assert [i for i,v in enumerate(x) if v]==[i for i,v in enumerate(y) if v]
    assert all(any(y[j]!=sign*x[(step*j+a)%len(x)] for j in range(len(x)))
               for sign,step,a in product((-1,1),(-1,1),range(len(x))))


def reflect(n,s,centre):
    def transform(x):
        def mean(j):
            return Q(x[j%n]+x[(j+n//2)%n],2)
        return tuple(x[j]+mean(2*centre-j)-mean(j) for j in range(n))
    for size in (1,2):
        for inds in combinations(s,size):
            x = embed(n,inds,[1]*size)
            y = transform(x)
            assert not any(y[j] for j in range(n) if j not in s)
            assert transform(y)==x and correlation(y)==correlation(x)
    x = embed(n,s,[3**i for i in range(len(s))])
    check(x,transform(x))


def coset(b,d,h):
    # Signal polynomial (b+d*z)(h(z)+w), z=w^3, modulo w^12-1.
    a = [b*h[j]+d*h[j-1] for j in range(4)]
    return embed(12,(0,3,6,9,1,4),a+[b,d])


def paired(deltas):
    return embed(12,(0,1,3,6,7,9),
                 [Q(p+sign*u,2) for sign in (1,-1)
                  for p,u in zip((33,49,65),deltas)])


if __name__ == '__main__':
    for n,s,centre in [(10,(0,1,2,5,7),1),(10,(0,1,3,5,6),3),
                       (12,(0,1,2,6,8),1),(12,(0,1,2,4,6,8),1)]:
        reflect(n,s,centre)
    for b,d in [(7,2),(3,11)]:
        check(coset(b,d,[1,3,-2,4]),coset(d,b,[1,3,-2,4]))
    check(paired([5,26,12]),paired([10,13,24]))
    print('Four quadratic identities by polarisation, two additional family witnesses passed.')
