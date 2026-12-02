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
