from fourier import principal_zero, combinations
for n in (5,6,7,10,11,13):
    for r in {2,3,n-3,n-2}:
        for indices in combinations(range(n),r):
            # Jacobi and F^{-1}=conj(F)/N reduce large principal sets.
            if r>n//2:
                indices = tuple(sorted(set(range(n))-set(indices)))
            assert not principal_zero(n,indices)
assert principal_zero(4,(0,2))
print("1.1 PASS all eligible principal sets, square-free N=5..13.")
