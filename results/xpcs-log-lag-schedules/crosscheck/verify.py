"""Reproduce the unrestricted small-N tables and adversarial controls.
Run with python3 -B to keep bytecode outside the deliverable.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from all_scales import witness
from distinct import bins, below_four
from order_types import possible
from prefix import assigned_witness, check, prefix_witness


def bin_counts(x, r, k):
    ds = [y-z for z,y in combinations(x,2)]
    return [sum(r**i <= d < r**(i+1) for d in ds) for i in range(k)]


def tables():
    # (real prefix, integer prefix, unrestricted distinct) for N = 2..6.
    rows = {
        '5/4': ((1,2,6,10,14),(1,1,1,1,1),(1,3,6,10,14)),
        '7/5': ((1,3,6,9,12),(1,1,1,1,1),(1,3,6,9,12)),
        '3/2': ((1,3,6,8,11),(1,3,6,8,11),(1,3,6,8,11)),
        '8/5': ((1,3,6,8,10),(1,3,5,7,9),(1,3,6,8,10)),
    }
    sharp = (1,3,5,7,9)
    for ratio in ('13/8', '7/4', '2', '5/2'):
        rows[ratio] = (sharp,sharp,sharp)
    for ratio, (real, integer, distinct) in rows.items():
        r = F(ratio)
        for n, (kr, ki, kd) in enumerate(zip(real, integer, distinct), 2):
            for slots, k in [(False,kr),(True,ki)]:
                w = prefix_witness(n,r,k,slots)
                assert check(w,r,k) and len(w) == n
                assert not slots or all(v.denominator == 1 for v in w)
                # F >= k+1 iff a witness exists for that prefix, so a single
                # negative call certifies all larger prefix lengths at once.
                assert k == comb(n,2) or prefix_witness(n,r,k+1,slots) is None
                if not slots:
                    if kr == kd:
                        assert len(bins(w,r)) >= kd
                    else:
                        other = witness(n,r,kd)
                        assert other is not None and len(bins(other,r)) >= kd
                    if n == 6 and r*r < r+1:
                        q = lcm(*(v.denominator for v in w))
                        print(r, 'N=6 witness', [int(v*q) for v in w], '/', q)
            if kd < comb(n,2) and (r*r < r+1 or n <= 4):
                assert not possible(n,r,kd+1)
        print(r,'passed',flush=True)


def controls():
    assert not check((0,2),F(2),1)  # Exact upper edge belongs to the next bin.
    assert not check((0,1,2,3),F(2),5)
    assert assigned_witness(3,F(2),(-2,0,2)) is None  # Separated triangle sides.
    assert possible(4,F(8,5),6) and not possible(4,F(13,8),6)
    assert bins((0,3,4,16), F(2)) == set(range(5))
    for r in (F(11,10),F(7,5),F(3,2),F(8,5),F(1618,1000)):
        assert len(bins(below_four(r),r)) == 6
    assert set(range(20)) <= bins([0]+[4**j for j in range(10)]+[10**6], F(2))
    assert bin_counts([0,1,2,3,8,18,66],2,7) == [3]*7
    assert min(bin_counts([0,1,2,5,17,65],2,7)) == 2
    assert not check([0,1,2,3,8,18,65],F(2),8)
    for n in range(4,21):
        assert min(bin_counts([0,1]+[4**j+1 for j in range(n-2)],2,2*n-5)) >= 2


if __name__ == '__main__':
    controls()
    tables()
