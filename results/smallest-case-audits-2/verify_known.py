"""BCE 2.1. All frequencies and frame positions, with a magnitude-changing control."""
from exact import Random, sample, stft

rng = Random(201)
for n in range(1,11):
    for _ in range(5):
        x, w = sample(rng,n), sample(rng,1)
        changed = [(-x[0][0],-x[0][1])] + x[1:]
        assert stft(x,w,1) == stft(changed,w,1)
        assert stft(x,w,1) != stft([(0,0)] + x[1:],w,1)
        if n > 1:  # fixing nonzero x[1] forces any global phase to be one
            assert x != changed and x[1] == changed[1]
assert stft([(1,0),(2,0)],[(1,0)],1) == [(1,0),(0,0),(4,0),(0,0)]
print("2.1 FAIL: W=L=1, N=2..10. Scalar case count at N=1 is -1.")

# Positive overlapping control: reconstruct norms from the unordered roots of
# t^2-S_r t+|C_r|^2, then propagate relative phases on the path of N-1 edges.
from fractions import Fraction
from math import isqrt
from exact import norm
for n in range(3,11):
    x,w = sample(Random(17*n),n),sample(Random(17*n+1),2)
    data = stft(x,w,1)
    roots = []
    for r in range(1,n):
        total = data[r*n][0]
        delta = total**2-4*norm(data[r*n+1])
        gap = isqrt(delta)
        assert gap*gap == delta
        roots.append({(total+gap)//2,(total-gap)//2})
    a,b = map(norm,w)
    shared = {Fraction(v,a) for v in roots[0]} & {Fraction(v,b) for v in roots[1]}
    assert shared == {norm(x[1])}
    u = shared.pop()
    recovered = [(data[n][0]-a*u)/b,u]
    for r in range(2,n):
        recovered.append((data[r*n][0]-b*recovered[-1])/a)
    assert recovered == list(map(norm,x))
print("Known W=2, L=1 repaired slice PASS N=3..10.")
