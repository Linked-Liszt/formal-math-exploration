from fourier import principal_zero, combinations
for n in (4,8,9,12):
    for r in range(2,n-1):
        s = min(r,n-r)
        indices = next(k for k in combinations(range(n),s) if principal_zero(n,k))
        if s != r:
            indices = tuple(sorted(set(range(n))-set(indices)))
            assert principal_zero(n,indices)
print("1.2 PASS a certified vanishing minor at every required size for N=4,8,9,12.")
