"""Integer inputs use __index__, or an exact rational with denominator one."""
from operator import index


def integer(value, name="coordinate"):
    if not isinstance(value, bool):
        try:
            return index(value)
        except TypeError:
            pass
        if getattr(value, "denominator", None) == 1:
            try:
                return index(value.numerator)
            except TypeError:
                pass
        if hasattr(value, "as_integer_ratio"):
            try:
                n,d = value.as_integer_ratio()
                if d == 1:
                    return index(n)
            except (ValueError, OverflowError, TypeError):
                pass
        if hasattr(value,"as_poly") and not value.is_Float:
            import sympy as sp
            if not value.has(sp.Float):
                try:
                    t = sp.Dummy()
                    poly = sp.Poly(sp.minpoly(sp.simplify(value),t,domain=sp.QQ),t)
                    if poly.degree() == 1:
                        return index(-poly.TC()/poly.LC())
                except (TypeError, ValueError, sp.PolynomialError, sp.polys.polyerrors.NotAlgebraic):
                    pass
    raise ValueError(f"{name} requires an exact integer")


def _flag(value, name):
    if type(value) is bool:
        return value
    bit = integer(value, name)
    if bit not in (0, 1):
        raise ValueError(f"{name} requires a Boolean flag")
    return bool(bit)
