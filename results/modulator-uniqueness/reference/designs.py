"""Constructions for all consecutive support sizes and the finite pinhole criterion.
Site counts are integral. Pinhole matrices and site positions have exact algebraic entries.
"""
import sympy as sp
from .recovery import Result
from .scalars import scalar, integer

def lanes(s):
    s = integer(s, "s")
    if type(s) is not int or s<2:
        raise ValueError('lane design requires at least two sites')
    h=[]
    for lag in range(1,s):
        for phase in (1,-1,sp.I,-sp.I):
            block=[0]*(s+lag)
            block[0],block[lag]=1,phase
            h.extend(block)
    return sp.Matrix(h)/(8*(s-1))

def pinhole(PB,B,period=None):
    """PB is the exact propagation matrix restricted to the open plate sites B."""
    PB=sp.Matrix(PB).applyfunc(lambda x: scalar(x,"pinhole entry"))
    B=[scalar(x,"pinhole site") for x in B]
    if period is not None:
        period=scalar(period,"pinhole period")
    if len(B)!=PB.rows or PB.cols<1 or PB.has(sp.Float):
        raise ValueError('need an exact matrix with one row per open site')
    delta=[scalar(u-v if period is None else (u-v)%period, "pinhole difference")
           for u in B for v in B if u!=v]
    if len(set(B))!=len(B) or 0 in delta or len(set(delta))!=len(delta):
        raise ValueError('pinhole differences overlap')
    null=PB.nullspace(iszerofunc=lambda x:scalar(x)==0)
    if null:
        return Result(False,False,(sp.zeros(PB.cols,1),null[0]),'unseen object')
    left=(PB.H*PB).inv()*PB.H
    axis=[]
    for i in range(PB.rows):
        e=sp.eye(PB.rows)[:,i]
        if all(scalar(x)==0 for x in PB*left*e-e):
            axis.append(left*e)
    if len(axis)>=2:
        active=sum(any(z!=0 for z in PB.row(j)) for j in range(PB.rows))
        return Result(active>=3,False,tuple(axis[:2]),'equal-energy spikes')
    return Result(True,True,reason='resolved pair products')
