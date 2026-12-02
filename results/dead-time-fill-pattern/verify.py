"""Exact finite-fill checks. Standard Python 3, a few seconds, below 100 MiB."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import accumulate, product
from math import comb, log, prod
from time import monotonic


def histogram(times, weights, tau, x, extending):
    """Return count masses and rho derivatives for integer weights, x=exp(-rho)."""
    states = {(None, 0): (Q(1), Q(0))}
    for i, (t, w) in enumerate(zip(times, weights, strict=True)):
        empty = x**w
        dq = w * empty
        new = defaultdict(lambda: [Q(0), Q(0)])
        for (last, k), (mass, derivative) in states.items():
            live = last is None or t - times[last] >= tau
            previous = None if live else last
            hit = (i if extending or live else last, k + live)
            for dest, p, slope in [((previous, k), empty, -dq), (hit, 1-empty, dq)]:
                new[dest][0] += p * mass
                new[dest][1] += p * derivative + slope * mass
        states = new
    law = defaultdict(lambda: [Q(0), Q(0)])
    for (_, k), (p, d) in states.items():
        law[k][0] += p
        law[k][1] += d
    assert sum(p for p, d in law.values()) == 1
    assert sum(d for p, d in law.values()) == 0
    return law


def moments(law):
    mean = sum(k*p for k, (p, d) in law.items())
    return (mean, sum(k*k*p for k, (p, d) in law.items()) - mean**2,
            sum(k*d for k, (p, d) in law.items()))


def exhaustive(times, weights, tau, x, extending):
    """Compare directly to Bernoulli product. Non-extending oracle: subset maximum."""
    n = len(times)
    counts = defaultdict(Q)
    for bits in product((0, 1), repeat=n):
        active = [t for t, b in zip(times, bits) if b]
        if extending:
            k = int(bool(active)) + sum(v-u >= tau for u, v in zip(active, active[1:]))
        else:
            k = max(sum(mask) for mask in product((0, 1), repeat=len(active))
                    if all(v-u >= tau for j, (u, a) in enumerate(zip(active, mask)) if a
                           for v, b in zip(active[j+1:], mask[j+1:]) if b))
        counts[k] += prod(1-x**w if b else x**w for b, w in zip(bits, weights))
    return counts


def par_moments(times, weights, tau, x):
    edges = [(j, i) for i, t in enumerate(times) for j in range(i) if t-times[j] < tau]
    pre = [sum(weights[j] for j, v in edges if v == i) for i in range(len(times))]
    p = [x**a - x**(a+w) for a, w in zip(pre, weights)]
    slope = sum((a+w)*x**(a+w)-a*x**a for a, w in zip(pre, weights))
    return sum(p), sum(v*(1-v) for v in p)-2*sum(p[j]*p[i] for j, i in edges), slope


def short_tests():
    x = Q(2, 3)
    for n in range(6):
        for gaps in product((1, 2), repeat=max(0, n-1)):
            ts = list(accumulate((0, *gaps)))[:n]
            ws = [(i+1) % 3 for i in range(n)]
            for tau, ext in product((0, 2, 3), (False, True)):
                law = histogram(ts, ws, tau, x, ext)
                oracle = exhaustive(ts, ws, tau, x, ext)
                assert all(law[k][0] == oracle[k] for k in range(n+1))
                assert law[0][0] == x**sum(ws)
                if ext:
                    assert moments(law) == par_moments(ts, ws, tau, x)

    for n, q in product(range(1, 11), (Q(0), Q(1, 3), Q(1, 2), Q(1))):
        x = 1-q
        for ext in (False, True):
            mean, variance, _ = moments(histogram(range(n), [1]*n, 1, x, ext))
            assert (mean, variance) == (n*q, n*q*x)
            mean, variance, _ = moments(histogram(range(n), [1]*n, 2, x, ext))
            if ext:
                b = q*x
                assert mean == q+(n-1)*b
                assert variance == q*x+(n-1)*b*(1-b)-2*((n>=2)*q*b+max(0,n-2)*b*b)
            else:
                r = -q
                a = q/(1+q)
                h = (n-1-n*r+r**n)/(1-r)**2
                jterm = r*(1-n*r**(n-1)+(n-1)*r**n)/(1-r)**2
                assert mean == a*(n-r*(1-r**n)/(1-r))
                factorial = 2*a*a*(comb(n,2)-(1+r)*h+jterm)
                assert variance == mean+factorial-mean**2
                tails = [sum(comb(n-k+1,j)*q**j*x**(n-k+1-j)
                             for j in range(k, n-k+2)) for k in range(1,(n+1)//2+1)]
                assert mean == sum(tails)
                assert variance == sum((2*k-1)*a for k,a in enumerate(tails,1))-mean**2

    for q in (Q(1, 3), Q(1, 2), Q(3, 4)):
        stats = [moments(histogram(ts,[1]*4,Q(3,2),1-q,True))
                 for ts in [(0,1,2,5),(0,1,4,5)]]
        assert all(m == 4*q-2*q*q and slope == 4*(1-q)**2 for m,v,slope in stats)
        assert stats[0][1]-stats[1][1] == 2*q**3*(1-q)
        if q == Q(1,2):
            assert [s[1] for s in stats] == [Q(1,2),Q(3,8)]


def table():
    x = Q(9,10)
    for name, ts, ws, tau in [
        ("uniform", list(range(0,4000,40)), [1]*100, 120),
        ("hybrid", [0]+list(range(800,3360,80)), [4]+[1]*32, 120),
        ("timing", list(range(0,4000,1000)), [1]*4, 1000),
    ]:
        for ext in (True, False):
            m, v, d = moments(histogram(ts,ws,tau,x,ext))
            if ext:
                assert (m,v,d) == par_moments(ts,ws,tau,x)
            if name == "hybrid" and ext:
                assert d == x*(4*x**3+62*x-30)
            coefficient = v/d**2
            # Only display formatting and evaluation of the named logarithm are inexact.
            row = (m, v, d, coefficient, Q(sum(ws), 4)**2 * coefficient,
                   v/m, sum(ws)*coefficient/log(10/9))
            print(name, "P" if ext else "NP", *(f"{float(a):.6f}" for a in row))


if __name__ == "__main__":
    start = monotonic()
    short_tests()
    table()
    print(f"All tests passed in {monotonic()-start:.2f} s")
