"""Exact first and second moments using E[Y^2]=lambda^2+lambda."""
from fractions import Fraction as F

def check(H, B, x):
    means = [sum(h*v for h,v in zip(row,x)) for row in H]
    for j,row in enumerate(B):
        assert [sum(b*h for b,h in zip(row,col)) for col in zip(*H)] == [
            int(i == j) for i in range(len(x))]
        mean = sum(b*y for b,y in zip(row,means))
        second = sum(b*c*(y*z + (y if i == k else 0))
                     for i,(b,y) in enumerate(zip(row,means))
                     for k,(c,z) in enumerate(zip(row,means)))
        yield second-mean**2, sum(abs(b*y) for b,y in zip(row,means))

H = [[F(2,3), F(1,3)], [F(1,3), F(2,3)]]
assert list(check(H, [[2,-1],[-1,2]], [1,1])) == [(5,3), (5,3)]
assert list(check([[F(1,2)]], [[2]], [2])) == [(4,2)]
print("Periodic example: 5 versus 3. One-tap full convolution: 4 versus 2.")
# Two-tap normalized PSF with full linear convolution of a single lit pixel.
# Least-squares left inverse H^T/(H^T H) for the 2-by-1 forward matrix.
assert list(check([[F(2,3)], [F(1,3)]], [[F(6,5),F(3,5)]], [1])) == [(F(27,25),1)]
print("Full two-tap convolution with least-squares decoding: 27/25 versus 1.")
