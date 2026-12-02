"""Exact rational inputs, including binary floats at their stored value."""
from fractions import Fraction


def rational(value, name="value"):
    try:
        if hasattr(value, "numerator") and hasattr(value, "denominator"):
            from operator import index
            return Fraction(index(value.numerator), index(value.denominator))
        q = Fraction(value)
        return Fraction(int(q.numerator),int(q.denominator)) if type(q.numerator) is not int else q
    except (ValueError, TypeError, OverflowError, ZeroDivisionError) as err:
        # Do not parse untrusted strings as symbolic expressions.
        if not hasattr(value, "as_poly"):
            raise ValueError(f"{name} requires a finite rational number") from err
    import sympy as sp
    try:
        if value.has(sp.Float):
            raise ValueError("inexact symbolic coefficient")
        x = sp.Dummy()
        poly = sp.Poly(sp.minpoly(sp.simplify(value), x, domain=sp.QQ), x)
        if poly.degree() == 1:
            return Fraction(-poly.TC()/poly.LC())
    except (TypeError, ValueError, sp.polys.polyerrors.BasePolynomialError) as err:
        raise ValueError(f"{name} requires a finite rational number") from err
    raise ValueError(f"{name} requires a rational number")


def _integer(value, name):
    if type(value) is int:
        return value
    q = rational(value, name)
    if isinstance(value, bool) or q.denominator != 1:
        raise ValueError(f"{name} requires an integer")
    return q.numerator


def _site(point):
    return tuple(_integer(v, "lattice coordinate") for v in point)


def _flag(value, name):
    if type(value) is bool:
        return value
    bit = rational(value, name)
    if bit not in (0, 1):
        raise ValueError(f"{name} requires a Boolean flag")
    return bool(bit)
