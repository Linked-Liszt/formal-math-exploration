"""Two consecutive translations of a dense window. Decode exact small inputs."""
from itertools import product
from math import gcd
import sympy as sp
from scan import algebraic_zero

BETA = (2+sp.I)/5


def design(n,step=1):
    """Return the known window w and intensity scale |C|² for its second scan."""
    if n<2 or gcd(step,n)!=1:
        raise ValueError("requires a nontrivial cycle and a generating scan step")
    root = sp.exp(2*sp.pi*sp.I/n)
    scale = (1-(-BETA)**n)**(-sp.Rational(1,n))
    mask = [None]*n
    mask[0] = sp.S.One
    for r in range(1,n):
        j = (r*step)%n
        mask[j] = mask[(j-step)%n]/(scale*(1+BETA*root**j))
    return tuple(sp.conjugate(z) for z in mask),sp.Abs(scale)**2


def spectra(power,mixed):
    """One or two inequivalent spectra, from exact rational consistent intensities.
    Divide the second pattern by the intensity scale from design() first.
    The component phase of each returned representative is fixed at one site.
    """
    a,b = (tuple(map(sp.sympify,row)) for row in (power,mixed))
    n = len(a)
    if n<2 or len(b)!=n or any(not x.is_Rational or x<0 for x in a+b):
        raise ValueError("expected two nonnegative rational intensity arrays")
    vertices = {k for k in range(n) if a[k]}
    options = {}
    for k in range(n):
        j = (k-1)%n
        real = (b[k]-a[k]-sp.Abs(BETA)**2*a[j])/2
        rad = sp.Abs(BETA)**2*a[k]*a[j]-real**2
        if rad<0:
            raise ValueError("inconsistent edge intensity")
        if j in vertices and k in vertices:
            imag = sp.I*sp.sqrt(rad)
            options[k] = (real+imag,real-imag) if rad else (real,)
    answers = []
    for terms in product(*options.values()):
        if len(options)==n and not algebraic_zero(sp.prod(terms)-BETA**n*sp.prod(a)):
            continue
        z = dict(zip(options,terms))
        values = [sp.S.Zero]*n
        remaining = vertices.copy()
        components = []
        while remaining:
            start = min(remaining)
            values[start] = sp.sqrt(a[start])
            remaining.remove(start)
            todo,component = [start],{start}
            while todo:
                j = todo.pop()
                for k in ((j+1)%n,(j-1)%n):
                    if k not in remaining:
                        continue
                    if k==(j+1)%n:
                        values[k] = sp.conjugate(z[k]/(BETA*values[j]))
                    else:
                        values[k] = z[j]/(BETA*sp.conjugate(values[j]))
                    values[k] = sp.simplify(values[k])
                    remaining.remove(k)
                    component.add(k)
                    todo.append(k)
            components.append(component)
        answers.append(tuple(values))
        if len(components)>1:
            answers.append(tuple(-v if k in components[0] else v for k,v in enumerate(values)))
        if len(answers)>=2:
            return answers[:2]
    if not answers:
        raise ValueError("edge choices do not close around the cycle")
    return answers


def object_from_spectrum(values,w):
    """Inverse native DFT, divided by the known first mask."""
    n = len(w)
    return tuple(sum(v*sp.exp(2*sp.pi*sp.I*k*j/n) for k,v in enumerate(values))/
                 (n*sp.conjugate(w[j])) for j in range(n))


def objects(power,mixed,step=1):
    """Return one original object, or two distinct partners, for this design."""
    w,_ = design(len(power),step)
    return [object_from_spectrum(y,w) for y in spectra(power,mixed)]
