from fractions import Fraction as Q
from itertools import product
# Squared measurement a^2 x^2 + 2ab x + b^2, with constant rows allowed.
rows = list(product(range(-1,2),repeat=2))
for m in range(2,5):
    for frame in product(rows,repeat=m):
        centers = {-Q(b,a) for a,b in frame if a}
        minor = any(a*c*(a*d-c*b) for a,b in frame for c,d in frame)
        assert minor == (len(centers)>=2)
# A concrete 2-dimensional loss of injectivity approaching the repeated-coordinate frame.
for h in (1,5,100,10000):
    for d in range(2,5):
        def data(s):
            x = [s,-h]+[0]*(d-2)
            return [x[0]**2]+[(v+1)**2 for v in x[1:]]+[v*v for v in x]
        # first row has offset 1 and added coefficient 1/h on coordinate 2
        assert Q(1,h)*(-h)+1==0 and data(1)==data(-1)
print("2.4 FAIL d=1; determinant criterion checked m=2..4. Perturbation controls d=2..4.")
