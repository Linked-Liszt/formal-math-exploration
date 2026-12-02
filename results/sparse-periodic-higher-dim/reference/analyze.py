"""Command-line front end. Each site is a JSON array; fractions may be strings."""
import argparse
from fractions import Fraction
import json

import sympy as sp
from recovery import analyze

def weight(value):
    if isinstance(value,list):
        if len(value)!=2:
            raise ValueError('Use [real,imag] for a complex weight')
        return weight(value[0])+sp.I*weight(value[1])
    if type(value) not in (int,str):
        raise ValueError('Use integers or quoted fractions')
    return sp.Rational(Fraction(value))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factors',type=json.loads)
    parser.add_argument('sites',type=json.loads)
    parser.add_argument('--weights',type=json.loads)
    parser.add_argument('--field',choices=['real','complex'],default='real')
    parser.add_argument('--fast',action='store_true',help='use only the direct witness constructions')
    args=parser.parse_args()
    try:
        v=analyze(args.factors,args.sites,None if args.weights is None else list(map(weight,args.weights)),
                  args.field,complete_witness=not args.fast)
    except (TypeError,ValueError,ZeroDivisionError) as exc:
        parser.error(str(exc))
    if v['twin'] is not None:
        v['twin']=[dict(site=j,weight=str(w)) for j,w in sorted(v['twin'].items())]
    print(json.dumps(v,indent=2))
