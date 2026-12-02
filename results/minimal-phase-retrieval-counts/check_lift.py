"""Check a rational polynomial identity with no CAS. Stdlib, sparse power products."""
import gzip
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

NAMES = [f'{group}{i}' for group in 'abcd' for i in range(3)]
ZERO = (0,)*len(NAMES)


def terms(line):
    """Parse Singular's expanded polynomial, e.g. -3/2*a0^2*c1+b2-1."""
    for term in line.strip().replace('-', '+-').split('+'):
        if not term:
            continue
        coefficient = Fraction(-1 if term.startswith('-') else 1)
        powers = list(ZERO)
        for factor in term.lstrip('-').split('*'):
            if factor[0].isdigit():
                coefficient *= Fraction(factor)
            else:
                name, _, exponent = factor.partition('^')
                powers[NAMES.index(name)] += int(exponent or 1)
        yield tuple(powers), coefficient


def check():
    # From pq=3< p,q >z and the two real sphere equations, independently
    # generate the twelve generators in projection.sing's order.
    inner = [f'a{i}*d{i}' for i in range(3)]+[f'b{i}*c{i}' for i in range(3)]
    generators = []
    for u,v in [('a','c'),('b','d')]:
        for l in range(5):
            convolution = [f'{u}{j}*{v}{l-j}' for j in range(3) if 0<=l-j<3]
            poly = '+'.join(convolution)
            if l == 1:
                poly = '+'.join('2*'+t for t in convolution)+''.join('-3*'+t for t in inner)
            generators.append(list(terms(poly)))
    for u,v in [('a','b'),('c','d')]:
        generators.append(list(terms('+'.join(f'{u}{j}*{v}{j}' for j in range(3))+'-1')))

    total = defaultdict(Fraction)
    with gzip.open(Path(__file__).with_name('projection-lift.txt.gz'),'rt') as f:
        for gen,line in zip(generators,f,strict=True):
            for powers,coeff in terms(line):
                for monomial,scale in gen:
                    key = tuple(a+b for a,b in zip(powers,monomial))
                    total[key] += coeff*scale
    if {k:v for k,v in total.items() if v} != {ZERO:1}:
        raise ValueError('the supplied multipliers do not sum to one')
    print('Rational Nullstellensatz identity verified by sparse multiplication.')


if __name__ == '__main__':
    check()
