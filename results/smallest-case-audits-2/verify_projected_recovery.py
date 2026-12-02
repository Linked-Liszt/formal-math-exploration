"""Exact sign-branch test with independent phases in Fourier-cosine coordinates."""
from itertools import product
from exact import Random, mul, conj, sample
rng = Random(3101)
for p in range(7,16,2):
    q = (p-1)//2
    for trial in range(8):
        while True:
            z = sample(rng,q)
            # Same modulus under conjugation, so normalization cancels for every branch.
            chain = [mul(mul(z[0],z[i]),conj(z[i+1])) for i in range(q-1)]
            chain.append(mul(z[0],mul(z[-1],z[-1])))
            if all(v[1] for v in chain) and all(mul(conj(chain[0]),v)[1] for v in chain[2:-1]):
                break
        def consistency(s):
            t = [v if sign==1 else conj(v) for v,sign in zip(chain,s)]
            return tuple(mul(conj(t[0]),mul(t[j],t[j+1]))[0] for j in range(1,q-1))
        target = consistency([1]*q)
        good = [s for s in product((1,-1),repeat=q) if consistency(s)==target]
        assert len(good)==2
        # Chain equations have homogeneous solutions delta_j=j*delta_1.
        # Terminal row delta_1+2 delta_q has coefficient p.
        assert 1+2*q == p
print("3.1 PASS projected recovery, p=7,9,11,13,15, 8 rational Fourier-coordinate trials each.")

# Repeat in the physical signal coordinates with integer theta and exact DFT.
from fourier import cyclotomic, divmod_monic
from holography import times
for p in range(7,16,2):
    q = (p-1)//2
    def star(v):
        return [v[-j%p] for j in range(p)]
    def remainder(v):
        return tuple(divmod_monic(v,cyclotomic(p))[1])
    def real_part(v):
        return remainder([a+b for a,b in zip(v,star(v))])
    def nonreal(v):
        return remainder(v) != remainder(star(v))
    for trial in range(4):
        x = [rng.randrange(-100,101) for _ in range(p)]
        z = []
        for k in range(1,q+1):
            coeff = [0]*p
            for j,v in enumerate(x):
                coeff[-j*k%p] += v
            z.append(coeff)
        chain = [times(times(z[0],z[j]),star(z[j+1])) for j in range(q-1)]
        chain.append(times(z[0],times(z[-1],z[-1])))
        assert all(map(nonreal,chain))
        assert all(nonreal(times(star(chain[0]),v)) for v in chain[2:-1])
        def check_branch(signs):
            v = [u if s==1 else star(u) for s,u in zip(signs,chain)]
            return tuple(real_part(times(star(v[0]),times(v[j],v[j+1]))) for j in range(1,q-1))
        target = check_branch([1]*q)
        assert sum(check_branch(s)==target for s in product((1,-1),repeat=q))==2
print("Projected recovery also passed 4 seeded integer time-domain signals per p.")
