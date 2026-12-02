"""White-box regression of individual filters against literal small combinatorics."""
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify as subject


def literal(word, size):
    return Counter("".join(word[i] for i in tup) for tup in combinations(range(len(word)), size))


def marked(word, a, b=None):
    size = a + 1 if b is None else a + b + 2
    return sum(m for pat, m in literal(word, size).items() if pat[a] == pat[-1] == "1")


def masks(indices, signs):
    return tuple(sum(1 << i for i, s in zip(indices, signs) if s == v) for v in (1, -1))


def check(n, k):
    size = (2 * max(comb(n,j) for j in range(k+1)) + 1).bit_length()
    exact = [subject.pack((comb(i,j) for j in range(k)), size) for i in range(n)]
    for parity in (0,1):
        positions = range(parity,n,2)
        expected = []
        for signs in product((-1,0,1),repeat=len(positions)):
            d = dict(zip(positions,signs))
            if d.get(0,1) != 1 or d.get(n-1,1) == 0:
                continue
            vals = [Fraction(i+parity-1,2) for i in positions]
            if all(sum(s * prod(x-h for h in range(j))/factorial(j)
                       for x,s in zip(vals,signs)).denominator == 1 for j in range(1,k)):
                expected.append((sum(exact[i]*s for i,s in d.items()), *masks(positions,signs)))
        assert sorted(expected) == sorted(subject.admissible_halves(n,k,parity,exact))
    true = [0,0]
    weights = subject.two_marks(n,k)
    for tail in product((-1,0,1),repeat=n-1):
        d = (1,)+tail
        if d[-1]==0 or any(sum(v*i**j for i,v in enumerate(d)) for j in range(k)):
            continue
        true[0] += 1
        plus,minus = masks(range(n),d)
        free = [i for i in range(n) if d[i]==0]
        expected = []
        for t in product((0,1),repeat=len(free)):
            common=sum(v<<i for v,i in zip(t,free))
            x,y=(format(z|common,f"0{n}b")[::-1] for z in (plus,minus))
            if all(marked(x,a,b)==marked(y,a,b) for a in range(k-1) for b in range(k-1-a)):
                expected.append(common)
        assert sorted(subject.completions(n,plus,minus,weights)) == sorted(expected)
        true[1]+=len(expected)
    assert subject.census(n,k)["counts"][2:]==true


def lower_and_cancel():
    for n in range(1,8):
        for w in map("".join, product("01",repeat=n)):
            rows = [literal(w,j) for j in range(n+1)]
            for k in range(1,n+1):
                assert marked(w,k-1)==sum(comb(i,k-1) for i,b in enumerate(w) if b=="1")
                for j in range(k):
                    derived=Counter()
                    for q,nq in rows[k].items():
                        for p,np in literal(q,j).items(): derived[p]+=np*nq
                    assert derived == Counter({p:m*comb(n-j,k-j) for p,m in rows[j].items()})
                # Reconstruct through-k counts after removing the first symbol,
                # in order of increasing length. Reverse to test the other end.
                for u in {w,w[::-1]}:
                    residual={"":1}
                    for j in range(1,k+1):
                        old=literal(u,j)
                        for pat in map("".join,product("01",repeat=j)):
                            residual[pat]=old[pat]-(residual[pat[1:]] if pat[0]==u[0] else 0)
                            assert residual[pat]==literal(u[1:],j)[pat]


if __name__=="__main__":
    lower_and_cancel()
    for n in range(3,11):
        for k in range(2,min(7,n)+1):
            check(n,k)
    w=subject.WITNESS
    bad=w[::-1]
    bad=bad[1]+bad[0]+bad[2:]  # changes 01 to 10, preserves weight
    try:
        subject.check_pair(w,bad,7)
    except ValueError as e:
        assert str(e)=="deck mismatch"
    else:
        raise AssertionError("accepted noncollision")
    print("layer tests passed")
