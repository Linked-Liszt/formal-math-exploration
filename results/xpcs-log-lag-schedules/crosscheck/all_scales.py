"""Finite exact decision for arbitrary distinct bins at any rational r>1.
An existence algorithm, generally much slower than the sharp bounds.
python3 all_scales.py N R K tests whether some N real times hit K bins.
"""
from fractions import Fraction as F
from math import comb, lcm
from sys import argv
from prefix import assigned_witness
from distinct import bins


def representatives(n, r, k):
    def extend(offsets, block):
        if len(offsets) == k:
            yield tuple(-v for v in reversed(offsets))
            return
        # Within this block, multiply by the common denominator so every
        # nonzero signed partial cycle sum is >= 1 in absolute value.
        q = lcm(*(v.denominator for i in block for v in (r**(-i),r**(1-i))))
        gap = 1
        while n*q*r**(1-block[-1]-gap) >= 1:
            gap += 1
        for g in range(1, gap+1):
            newblock = [0] if g == gap else block+[block[-1]+g]
            yield from extend(offsets+[offsets[-1]+g], newblock)
    yield from extend([0], [0])


def witness(n, r, k):
    if not (n >= 2 and r > 1 and 1 <= k <= comb(n,2)):
        raise ValueError('require n>=2, r>1 and 1<=k<=n choose 2')
    for indices in representatives(n,r,k):
        x = assigned_witness(n,r,indices)
        if x is not None:
            assert set(indices) <= bins(x,r)
            return x
    return None


if __name__ == '__main__':
    print(witness(int(argv[1]), F(argv[2]), int(argv[3])))
