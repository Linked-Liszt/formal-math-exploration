"""Replay exact, interval and numerical checks, using the installed tools environment."""
import itertools
import unittest
import sympy as sp
from identity import four_bin,binary_fail
from conditioning import check
from reference import test_recovery
from reference.certificates import certify,rational,roots
from reference.generic import split_fiber
from simulation import demo

def audit_corner():
    # A Laurent polynomial specialization with four independent arbitrary phases.
    a,b,c,d,u,v=sp.symbols('a b c d u v',nonzero=True)
    f=[1,3,4,2]
    mask=[a,b,c,d]
    g=[a*d*f[3-j]/(mask[j]*mask[3-j]) for j in range(4)]
    assert g[0]==2 and g[3]==1
    def wave(values):
        return sum(x*y*z for x,y,z in zip(values,mask,[1,u,v,u*v]))
    inv={x:1/x for x in (a,b,c,d,u,v)}
    assert sp.cancel(wave(g)-a*d*u*v*wave(f).xreplace(inv))==0

if __name__=='__main__':
    suite=unittest.defaultTestLoader.loadTestsFromModule(test_recovery)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    audit_corner()
    assert four_bin(False) and four_bin(True) and not four_bin(False,2)
    assert all(binary_fail(n) for n in (4,5,6))
    ph=list(map(rational,[1,2,-10,-3,5,4]))
    for s in (2,3):
        for S in itertools.combinations(range(6),s):
            assert certify(6,s,ph,0 if s==2 else 2,(2,3),S)
    for s in (9,10):
        assert split_fiber(2*s,s,roots('10203333103033032102'[:2*s]))
    check()
    demo()
    print('All checks passed.')
