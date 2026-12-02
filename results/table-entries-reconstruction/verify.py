"""Literal witness checks and negative controls; standard library only."""
from collections import Counter
from itertools import combinations, groupby, product

def deck(xs, k):
    return Counter(tuple(sorted(card).index(x) for x in card)
                   for card in combinations(xs,k))

def distances(xs):
    return Counter(y-x for x,y in combinations(sorted(xs),2))

def main():
    for n in range(8,13):
        tail = list(range(8,n))
        a = [1,3,0,2,6,4,7,5]+tail
        b = [2,0,3,1,5,7,4,6]+tail
        assert sorted(a)==sorted(b)==list(range(n)) and a!=b
        assert deck(a,4)==deck(b,4) and deck(a,5)!=deck(b,5)
    a = [0,3,17,19,25,30]
    b = [0,3,5,16,22,30]
    assert a!=b and a!=[30-x for x in b[::-1]]
    assert distances(a)==distances(b)
    assert distances(a)!=distances([0,3,6,16,22,30])
    ruler = [0,1,2,3,8,12,14,18,21,26,28,31,35,39,44,47,50,54,55,56]
    assert len(set(ruler))==20 and max(ruler)-min(ruler)==56
    assert max(distances(ruler).values())==5
    broken = [4 if x==8 else x for x in ruler]
    assert max(distances(broken).values())>5

    def runs(bits):
        return tuple(sum(block) for bit,block in groupby(bits) if bit)

    for n,expected in enumerate((1,4,14,52,210,816,3206)):
        fibers=Counter()
        for grid in product(range(4),repeat=n):
            clues=(tuple(x.bit_count() for x in grid),
                   runs(x&1 for x in grid),runs(x>>1 for x in grid))
            fibers[clues]+=1
        assert sum(size==1 for size in fibers.values())==expected
    print("Permutation, homometry and ruler witnesses and literal nonograms through height 6 passed.")

if __name__=="__main__":
    main()
