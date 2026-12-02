"""BCE 3.4. Compare product location, residue scaling and modulation exponents."""
from math import gcd
for n in range(1,16):
    for step in range(1,n+1):
        a = gcd(n,step)
        rcount = n//a
        for r in range(rcount):
            for j in range(n):  # includes every possible supported window index
                i = (r*step-j)%n
                assert i%a == (-j)%a
                assert (i//a + (j+a-1)//a - r*step//a)%rcount == 0
print("3.4 PASS N=1..15, all steps 1..N and widths 1..N.")
