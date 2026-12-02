"""Generate the kth inequivalent twelve-source configuration, k >= 0 (rapid height growth)."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

OLD = Path(__file__).resolve().parents[1]/'seven-point-xrays'
sys.path.append(str(OLD))
from elliptic import add, make

CURVE = (Q(359,320),Q(663,6400),Q(663,6400),0,0)
A = (Q(-663,4900),Q(33813,1372000))

def generate(k):
    if type(k) is not int or k<0:
        raise ValueError('nonnegative integer required')
    n,base,P = 2*k+1,A,None
    while n:
        if n%2:
            P=add(CURVE,P,base)
        n//=2
        if n:
            base=add(CURVE,base,base)
    return make(CURVE,(0,0),12,P)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('k',type=int)
    k=ap.parse_args().k
    from verify import verify
    w=generate(k)
    verify(w)
    sys.set_int_max_str_digits(0)
    print(json.dumps(w))
