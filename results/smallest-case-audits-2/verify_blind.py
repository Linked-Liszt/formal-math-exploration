"""BCE 2.4. Short overlapping two-position scans and conjugate-swapped full windows."""
from exact import Random, sample, stft, conj, norm, mul

rng = Random(204)
def distinct_ratios(x,y,j,k):
    return norm(y[j])*norm(x[k]) != norm(y[k])*norm(x[j])

for n in range(2,11):
    for _ in range(5):
        x,w = sample(rng,n),sample(rng,n)
        y,v = list(map(conj,w)),list(map(conj,x))
        assert stft(x,w,1) == stft(y,v,1)
        assert any(distinct_ratios(x,y,0,k) for k in range(1,n))
for n in (4,6,8,10):
    a = n//2
    for width in range(a+1,n):
        x = [(j+1,0) for j in range(n)]
        w = sample(rng,width)
        y = [conj(x[(1-width-j)%n]) for j in range(n)]
        v = list(map(conj,reversed(w)))
        assert stft(x,w,a) == stft(y,v,a)
        assert any(distinct_ratios(x,y,j,j+a) for j in range(a))
x,w = [(j,0) for j in (1,2,3,4)],[(j,0) for j in (1,2,5)]
y,v = [(j,0) for j in (3,2,1,4)],list(reversed(w))
assert stft(x,w,2) == stft(y,v,2)
assert stft(x,w,2) != stft(y,w,2)
# N=2 full-support witness and N=1 measurement count
assert stft([(1,0),(2,0)],[(1,0),(3,0)],1) == stft([(1,0),(3,0)],[(1,0),(2,0)],1)
assert 3 + 3*(1-1-2) == -3
print("2.4 FAIL: full windows N=2..10; all short overlapping widths at N=4,6,8,10 with two frames.")

# Real differential of eight independent intensity coordinates at rational points.
# Central differencing is exact (degree at most two in any ONE real input).
from exact import rref
def coordinates(flat):
    z = list(zip(flat[::2],flat[1::2]))
    data = stft(z[:4],z[4:],2)
    return [s for start in (0,4) for s in
            (data[start][0],*data[start+1],data[start+2][0])]
for seed in (4,9,14):
    sample_points = sample(Random(seed),7)
    point = [v for z in sample_points for v in z]
    derivatives = []
    for j in range(14):
        hi,lo = point[:],point[:]
        hi[j] += 1
        lo[j] -= 1
        derivatives.append([a-b for a,b in zip(coordinates(hi),coordinates(lo))])
    assert len(rref(derivatives)[1])==8
print("N=4 W=3 L=2: exact real Jacobian rank 8/8 at three integer points.")

# Compare the measured squared intensities directly, at the four 4th roots.
fixture = stft([(j,0) for j in (1,2,3,4)],[(j,0) for j in (1,2,5)],2)
for offset,expected in [(0,(576,260,64,260)),(4,(144,20,16,20))]:
    a,b,c,d = [z[0] for z in fixture[offset:offset+4]]
    assert (a+b+c+d,a-c,a-b+c-d,a-c)==expected

# N=3, width 2: full three-frequency frames give exact S and one complex edge.
from fractions import Fraction
from math import isqrt
for seed in range(10):
    x = sample(Random(404+seed),3)
    # Pythagorean window ensures the intermediate positive square roots are rational.
    w = [(1,0),(3,4)]
    lags = stft(x,w,1)
    s = [lags[3*r][0] for r in range(3)]
    edge = [lags[3*r+1] for r in range(3)]
    e = list(map(norm,edge))
    u = [isqrt((e[r]*e[(r+1)%3])//e[(r+2)%3]) for r in range(3)]
    assert all(u[r]**2*e[(r+2)%3] == e[r]*e[(r+1)%3] for r in range(3))
    rows = [[u[r],u[r-1],s[r]] for r in range(3)]
    reduced,pivots = rref(rows)
    assert pivots == [0,1] and [row[2] for row in reduced[:2]] == [Fraction(1,5),5]
    # With the script's lag convention the product has phase +3 arg(w1).
    product_edge = mul(mul(edge[0],edge[1]),edge[2])
    assert product_edge == tuple(v*norm(x[0])*norm(x[1])*norm(x[2])
                                 for v in mul(mul(w[1],w[1]),w[1]))
print("N=3 W=2 L=1: 6-sample bound below quotient dimension 7; full-data inversion control.")
