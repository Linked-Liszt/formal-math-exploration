"""Solve the reference cross-correlation for a single Fourier detector impulse.
Store scaled Fourier polynomials in Z[z]/(z^m-1), reduce differences by Phi_m.
"""
from fourier import divmod_monic, cyclotomic

def sub(a,b):
    return [x-y for x,y in zip(a,b)]

def times(a,b):
    m = len(a)
    c = [0]*m
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[(i+j)%m] += x*y
    return c

def check(reference):
    for n in range(1,5):
        if reference=='slit':
            offsets = [(i,0) for i in range(n)]
        elif reference=='pinhole':
            offsets = [(0,0)]
        else:
            offsets = [(i,j) for i in range(n) for j in range(n)]
        for m in range(4*n-1,4*n+2):
            def factor(k):
                a = [0]*m
                a[0] = 1+2*(n-1)
                a[k%m] -= n-1
                a[-k%m] -= n-1
                return a
            constant = [n]+[0]*(m-1)
            for k in range(m):
                for l in range(m):
                    image = {}
                    energy = [0]*m
                    for i in range(n):
                        for j in range(n):
                            # A common unit-modulus factor from the crop origin cancels.
                            pixel = [0]*m
                            pixel[(i*k+j*l)%m] = 1
                            for u,v in offsets:
                                if (u or v) and i>=u and j>=v:
                                    pixel = sub(pixel,image[i-u,j-v])
                            image[i,j] = pixel
                            squared = times(pixel,[pixel[-t%m] for t in range(m)])
                            energy = [a+b for a,b in zip(energy,squared)]
                    expected = times(factor(k) if reference!='pinhole' else constant,
                                     factor(l) if reference=='block' else constant)
                    assert not any(divmod_monic(sub(energy,expected),cyclotomic(m))[1])
                    if reference=='slit' and n==2 and m==8 and (k,l)==(4,0):
                        printed = times(constant,factor(l))
                        assert divmod_monic(energy,cyclotomic(m))[1] == [10,0,0,0]
                        assert printed == [2]+[0]*7
                    if reference=='slit' and n==2 and m==7 and (k,l)==(1,0):
                        assert any(divmod_monic(sub(energy,times(constant,factor(l))),cyclotomic(m))[1])
