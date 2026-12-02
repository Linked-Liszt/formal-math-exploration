"""Exact checks, standard library only. Small polynomial arrays, under 32 MB.

Coefficients are in ascending order. For fixed counts we retain a common
denominator (1+t)^r and also report the reduced fraction for each dilate.
"""
from itertools import product
from math import comb


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def mul(left, right):
    out = [0] * (len(left) + len(right))
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return trim(out)


def power(poly, exponent):
    out = [1]
    for _ in range(exponent):
        out = mul(out, poly)
    return out


def numerators(count, p, q, m):
    # Ordinary h* has degree < p+q. The fixed quasipolynomial has
    # period dividing two and degree <= p-1 on each parity class.
    # Thus H=(1-t^2)^p F has degree < 2p (p-th differences).
    limit = 2 * (p + q) + 2
    total, fixed = zip(*(count(m * k) for k in range(limit)))
    a = mul(total, power([1, -1], p + q))[:limit]
    h = mul(fixed, power([1, 0, -1], p))[:limit]
    assert not any(a[p + q:]) and not any(h[2 * p:])
    r = max(0, p - q)
    top = mul(trim(h), power([1, 1], max(0, q - p)))
    return trim(a), top, r


def reduced(top, r):
    while r and sum((-1)**i * x for i, x in enumerate(top)) == 0:
        quot = []
        last = 0
        for c in top:
            last = c - last
            quot.append(last)
        assert quot.pop() == 0
        top = quot
        r -= 1
    return top, r


def effective(a, top, r):
    b, r = reduced(top, r)
    if r:
        return False
    size = max(len(a), len(b))
    a = a + [0] * (size - len(a))
    b = b + [0] * (size - len(b))
    assert all((x - y) % 2 == 0 for x, y in zip(a, b))
    return all(x >= abs(y) for x, y in zip(a, b))


def boxes(sides, flipped):
    # x_i ranges from 0 to k*sides[i]. Reflected coordinates satisfy
    # 2*x_i = k*sides[i]. Enumerate each independent interval.
    def counts(k):
        total = fixed = 1
        for i, side in enumerate(sides):
            end = k * side
            total *= end + 1
            fixed *= sum(2*x == end for x in range(end+1)) if i in flipped else end + 1
        return total, fixed
    return counts


def simplex(k, dimension):
    # Standard simplex, first two coordinates swapped. Stars and bars
    # counts the remaining coordinates including the slack coordinate.
    return (comb(k + dimension, dimension),
            sum(comb(k - 2*x + dimension-2, dimension-2) for x in range(k//2+1)))


def diamond(k):
    # |x|+|y| <= k, with (x,y) -> (-x,-y)
    return sum(2*(k-abs(x))+1 for x in range(-k, k+1)), 1


def example53(k):
    # Layer s=y1+y2. Then s <= x <= 2k-s, and 0 <= z <= k.
    total = fixed = 0
    for s in range(k + 1):
        weight = (2*(k-s)+1)*(k+1)
        total += (s+1)*weight
        if s % 2 == 0:
            fixed += weight
    return total, fixed


def example55(k):
    # conv((T,0),(0,T)), T=conv((1,0),(0,1),(1,1)), swapping blocks.
    # A pair of nonnegative integral blocks u,v belongs to the k-th slice
    # iff max(u)+max(v) <= k <= sum(u)+sum(v). Indeed the mass on T in
    # the first block ranges over [max(u),sum(u)], and likewise for v.
    total = sum((2*i+1)*(k-i+1)**2 for i in range(k+1)) - comb(k+3, 4)
    fixed = sum(2*(i+j) >= k for i in range(k//2+1) for j in range(k//2+1))
    return total, fixed


def cases():
    for width in range(1, 5):
        yield f"segment {width}", 1, 1, boxes((width,), {0})
    for w, h in product(range(1, 4), repeat=2):
        for flip in ({0}, {0, 1}):
            yield f"box {w}x{h} flip{len(flip)}", 3-len(flip), len(flip), boxes((w, h), flip)
    yield "diamond", 1, 2, diamond
    for d in range(2, 6):
        yield f"simplex dim {d}", d, 1, lambda k, d=d: simplex(k, d)
    yield "Clarke 5.5", 3, 2, example55
    yield "Clarke 5.3", 4, 1, example53


def main():
    cases_run = effective_bases = 0
    for label, p, q, count in cases():
        cases_run += 1
        a, btop, r = numerators(count, p, q, 1)
        base = effective(a, btop, r)
        effective_bases += base
        if label == "Clarke 5.5":
            assert a == [1, 1, 1] and reduced(btop, r) == ([1, -1, 1], 0)
        if label == "Clarke 5.3":
            assert a == [1, 5, 2] and reduced(btop, r) == ([1, 3, 2], 0)
        for m in range(1, 8):
            am, bm, rm = numerators(count, p, q, m)
            assert rm == r
            ok = effective(am, bm, r)
            if base or m % 2 == 0:
                assert ok
            s = [1]*m
            assert am == trim(mul(a, power(s, p+q))[::m])
            if m % 2:
                signed = [(-1)**j for j in range(m)]
                # Clear the common denominator (1+t)^r AFTER extraction.
                # Its pullback (1+t^m)^r cancels the original denominator
                # with an extra factor S_m(-t)^r, even for nonpolynomials.
                pred = mul(mul(btop, power(s, p)), power(signed, q+r))
                assert bm == trim(pred[::m])
            top, den = reduced(bm, r)
            print(f"{label}, m={m}: a={am}, b={top}/(1+t)^{den}, effective={ok}")
    print(f"Passed {cases_run} cases, {effective_bases} effective bases, "
          f"{6*cases_run} dilates with m=2..7.")


if __name__ == "__main__":
    main()
