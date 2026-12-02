"""Exhaust five-label lag relations using integer orthogonal projection; <10 MB."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def project(x,v):
    # Scale the orthogonal projection to avoid division.
    return tuple(dot(v,v)*a-dot(x,v)*b for a,b in zip(x,v))


def monotone(group, signs):
    """True when all edge products weakly change one way, at least one strictly."""
    ends = {signs[i] for pair in group for i in pair}
    return (1 in ends) != (-1 in ends)


def classify(s):
    if len(set(s))<5:
        return 'coincident'
    groups=defaultdict(list)
    for i,j in combinations(range(5),2):
        groups[min(diff(s[i],s[j]),diff(s[j],s[i]))].append((i,j))
    # For two positive rival assignments enumerate signs of all five changes.
    # A singleton edge has either two fixed ends or opposite changes.
    # Any group with a strict one-way change in its sum excludes those signs.
    for signs in product((-1,0,1),repeat=5):
        if any(signs) and all(not monotone(g,signs) for g in groups.values()):
            break
    else:
        return 'unique by signs'
    for c in s:
        if all(diff(tuple(2*a for a in c),v) in s for v in s):
            return 'symmetric'
    for a,b,c,d,e in permutations(s):
        u=diff(b,a)
        if u==diff(c,b):
            for k in (1,2):
                if diff(e,d)==tuple(k*a for a in u):
                    return f'spacing {k}'
    raise AssertionError(s)


def main():
    unit=[tuple(int(i==j) for i in range(5)) for j in range(5)]
    # Two equal unoriented segments correspond to equality of two pair sums,
    # allowing repeated labels in those sums (midpoints).
    sums={tuple(a+b for a,b in zip(x,y)) for x,y in combinations_with_replacement(unit,2)}
    relations=set()
    for x,y in combinations(sorted(sums),2):
        d=diff(y,x)
        relations.add(tuple(a//gcd(*d) for a in d))
    counts=Counter()
    for r in range(3):
        for basis in combinations(sorted(relations),r):
            orth=[]
            for v in basis:
                if orth:
                    v=project(v,orth[0])
                orth.append(v)
            s=unit
            for v in orth:
                s=[project(x,v) for x in s]
            counts[classify(s)]+=1
    print(len(relations),counts)
    assert len(relations)==55 and sum(counts.values())==1541


if __name__=='__main__':
    main()
