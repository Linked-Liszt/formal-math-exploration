"""Independent run-length verifier and literal finite oracles, standard library."""
import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, groupby, product
from math import comb, factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Read only the printed witness data, never the submitted implementation.
rows = next(ast.literal_eval(n.value) for n in ast.parse((ROOT / "verify.py").read_text()).body
            if isinstance(n, ast.Assign) and n.targets[0].id == "PAIRS")


def run_deck(w, k):
    table = {"": 1}
    for b, run in groupby(w):
        size = len(list(run))
        new = Counter(table)
        for p, count in table.items():
            for j in range(1, min(k-len(p), size)+1):
                new[p+b*j] += count*comb(size, j)
        table = new
    return Counter(table)


def check(x, y, k):
    assert x != y and k <= len(x) == len(y)
    a, b = run_deck(x, k), run_deck(y, k)
    return all(a[p] == b[p] for p in words(k))


def words(n):
    return map("".join, product("01", repeat=n))


def small():
    for n in range(1, 9):
        grouped = {k: {} for k in range(1, n+1)}
        for w in words(n):
            counts = Counter("".join(w[i] for i in subset)
                             for j in range(n+1) for subset in combinations(range(n), j))
            assert counts == run_deck(w, n)
            reversed_counts = run_deck(w[::-1], n)
            unequal = [len(p) for p in counts if counts[p] != reversed_counts[p]]
            assert not unequal or min(unequal) % 2 == 0
            for k in range(1, n+1):
                level = [counts[p] for p in words(k)]
                # A deck class fixes every lower count, including empty.
                key = tuple(level)
                lower = tuple(counts[p] for j in range(k) for p in words(j))
                if key in grouped[k]:
                    old, previous = grouped[k][key]
                    assert previous == lower
                    for x, y in ((old,w),(old[::-1],w[::-1])):
                        if x[0] == y[0]:
                            assert run_deck(x[1:],k) == run_deck(y[1:],k)
                        assert run_deck(x+'0',k) == run_deck(y+'0',k)
                grouped[k][key] = w, lower
            # All wildcard masks through degree four, both gap-count formula
            # and literal expansion. All index choices included.
            for j in range(1, min(4,n)+1):
                for mask in product("1?", repeat=j):
                    marks = [i for i,c in enumerate(mask) if c=='1']
                    boundaries = [-1,*marks,j]
                    gaps = [b-a-1 for a,b in zip(boundaries,boundaries[1:])]
                    total = 0
                    for take in combinations((i for i,c in enumerate(w) if c=='1'),len(marks)):
                        u = [-1,*take,n]
                        total += prod(comb(b-a-1,g) for a,b,g in zip(u,u[1:],gaps))
                    assert total == sum(counts[p] for p in words(j)
                                        if all(p[i]=='1' for i in marks))
    # Test exact rational fractional-binomial scaling for both signs,
    # including the largest index and highest degree used in the submission.
    for i in range(73):
        z = Fraction(i-(i%2==0),2)
        for a in range(9):
            v = prod(z-r for r in range(a))/factorial(a) if a else Fraction(1)
            assert (v*2**(a+a-a.bit_count())).denominator == 1


def main():
    small()
    for k in (7,8,9):
        decks=set()
        for x,y in rows[k]:
            assert check(x,y,k)
            d=run_deck(x,k)
            decks.add(tuple(d[p] for p in words(k)))
            assert sum(d[p] for p in words(k))==comb(len(x),k)
            if k==8: assert x==x[::-1] and y==y[::-1] and not check(x,y,9)
            if k==9: assert x==y[::-1] and check(x,y,8)
            if k==7: assert x==y[::-1] and not check(x,y,8)
            # Negative test preserves weight and length.
            j=next(i for i in range(len(y)-1) if y[i]!=y[i+1])
            mutant=y[:j]+y[j:j+2][::-1]+y[j+2:]
            assert not check(x,mutant,k)
        assert len(decks)==len(rows[k])
        print(k,len(rows[k]),len(decks),comb(len(x),k))
    print("literal and negative tests passed")


if __name__=="__main__": main()
