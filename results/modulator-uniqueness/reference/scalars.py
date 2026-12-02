"""Canonical embedded algebraic scalars. Rational components stay in QQ.

For irrational real components, a square-free minimal polynomial and certified
root separation identify the conjugate. Independent same-sign square roots use
quadratic norms and their extremal root. Small quadratics stay readable.
"""
from functools import lru_cache
from math import gcd, isqrt

import sympy as sp


def _extremal_surd(value):
    """Select the extremal conjugate of a sum of independent square roots."""
    if not value.is_Add or len(value.args) < 3:
        return None
    offset, terms = value.as_coeff_Add()
    factors = []
    radicands = 1
    direction = None
    for term in sp.Add.make_args(terms):
        coeff, radical = term.as_coeff_Mul()
        if not (coeff.is_Rational and radical.is_Pow and radical.exp == sp.S.Half
                and radical.base.is_Integer and radical.base > 1):
            return None
        n = int(radical.base)
        if gcd(n, radicands) != 1 or isqrt(n)**2 == n:
            return None
        positive = coeff > 0
        if direction is not None and positive != direction:
            return None
        direction = positive
        radicands *= n
        factors.append(coeff**2 * n)
    if len(factors) < 3:
        return None
    # Pairwise coprime nonsquares admit independent sign changes. With
    # common-sign coefficients the desired root is the largest or smallest.
    x = sp.Poly(sp.Symbol("x"), domain=sp.QQ)
    poly = x - offset
    for d in factors:
        # Horner evaluation P(x+sqrt(d)) = even(x) + sqrt(d)*odd(x).
        even = odd = x.zero
        for c in poly.all_coeffs():
            even, odd = x*even + d*odd + c, x*odd + even
        poly = even**2 - d*odd**2
    return sp.CRootOf(poly, -1 if direction else 0)


@lru_cache(maxsize=2048)
def _real(value):
    if value.is_Rational:
        return value
    if isinstance(value, sp.CRootOf) and value.poly.degree() > 2:
        return value
    extremum = _extremal_surd(value)
    if extremum is not None:
        return extremum
    value = sp.simplify(value)
    if value.is_Rational:
        return value
    t = sp.Dummy()
    poly = sp.Poly(sp.minpoly(value, t, domain=sp.QQ), t)
    if poly.degree() == 1:
        return -poly.TC()/poly.LC()
    for root in poly.real_roots(radicals=poly.degree() == 2):
        if poly.same_root(root, value):
            return root
    raise ValueError("no matching isolated real root")


def scalar(value, name="coefficient"):
    try:
        if isinstance(value, (str, bytes, bool)):
            raise ValueError("expected a numeric scalar")
        expr = sp.sympify(value)
        if not isinstance(expr, sp.Expr) or expr.has(sp.Float):
            raise ValueError("expected an exact algebraic number")
        if expr.is_Rational:
            return expr
        if expr.free_symbols:
            expr = sp.simplify(expr)
        if expr.free_symbols or expr.is_finite is False:
            raise ValueError("requires a finite constant")
        # SymPy leaves re(CRootOf) unevaluated. In a cubic with a
        # conjugate pair, Vieta expresses both parts using the real root.
        replacements = {}
        for root in expr.atoms(sp.CRootOf):
            if root.is_real or root.poly.degree() != 3:
                continue
            poly = root.poly.monic()
            real_root = sp.CRootOf(poly.as_expr(), 0)
            a = (-poly.nth(2) - real_root)/2
            b = sp.sqrt(poly.nth(1) - 2*a*real_root - a*a)
            replacements[root] = a + (-1 if root.index == 1 else 1)*sp.I*b
        if replacements:
            expr = expr.xreplace(replacements)
        real, imag = expr.as_real_imag()
        return _real(real) + sp.I*_real(imag)
    except (ValueError, TypeError, NotImplementedError, OverflowError, sp.polys.polyerrors.BasePolynomialError) as err:
        raise ValueError(f"{name} requires an exact algebraic number: {err}") from err

def integer(value, name):
    if type(value) is int:
        return value
    q = scalar(value, name)
    if not q.is_Integer:
        raise ValueError(f"{name} requires an exact integer")
    return int(q)


def _flag(value, name):
    if type(value) is bool:
        return value
    bit = integer(value, name)
    if bit not in (0, 1):
        raise ValueError(f"{name} requires a Boolean flag")
    return bool(bit)
