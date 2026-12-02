"""Exact vertex exposure, ray counts, full small specimens, and independent GP cosets."""
import ast
import json
import re
import subprocess
import sys
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,product
from math import gcd,lcm
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def area(a,b,c):
    return (a[0]-c[0])*(b[1]-c[1])-(a[1]-c[1])*(b[0]-c[0])


def hull(points):
    points=sorted(set(points))
    if len(points)<2:return points
    result=[]
    a=points[0]
    while not result or a!=result[0]:
        result.append(a)
        b=next(v for v in points if v!=a)
        for v in points:
            turn=area(a,b,v)
            if turn<0 or (turn==0 and sum((v[i]-a[i])**2 for i in (0,1))>
                           sum((b[i]-a[i])**2 for i in (0,1))): b=v
        a=b
    return result


def edges(h):return zip(h,h[1:]+h[:1])


def fill(points):
    h=hull(points)
    if len(h)<2:return set(h)
    bounds=[range(min(s),max(s)+1) for s in zip(*h)]
    return {p for p in product(*bounds) if all(area(a,b,p)>=0 for a,b in edges(h))}


def key(p,q,directed):
    x,y=q[0]-p[0],q[1]-p[1]
    if x==y==0:return 'source'
    slope=Fraction(y,x) if x else 'vertical'
    return slope,((x or y)>0 if directed else None)


def equal(a,b,ps,directed):
    return all(Counter(key(p,q,directed) for q in a)==Counter(key(p,q,directed) for q in b) for p in ps)


def avoided(ps,sites):
    for p,q in combinations(ps,2):
        signs=[area(p,q,s) for s in sites]
        if min(signs)<=0<=max(signs):return False
    return True


def gp_points(name):
    curve,a,m=('[ -55,-448,-448,0,0 ]','[-224,-4704]',7) if name=='seven' else (
        '[359/320,663/6400,663/6400,0,0]','[-663/4900,33813/1372000]',12)
    program=f'E=ellinit({curve}); A={a}; T=[0,0]; print(ellorder(E,T)); print(ellisoncurve(E,A));\n'
    program+=f'for(j=1,3,for(i=0,{m-1},print(elladd(E,ellmul(E,A,[1,3,-4][j]),ellmul(E,T,i)))))\n'
    data=subprocess.check_output(['gp','-fq'],input=program,text=True).splitlines()
    assert data[:2]==[str(m),'1']
    rational=[tuple(map(Fraction,line.strip('[]').split(','))) for line in data[2:]]
    scales=[lcm(*(p[i].denominator for p in rational)) for i in range(2)]
    return [tuple(int(x*s) for x,s in zip(p,scales)) for p in rational]


def switch(red,blue,ps,small=False,max_collinear=2):
    v=red+blue;h=hull(v)
    assert len(set(v+ps))==len(v+ps) and set(h)==set(v)
    assert max(sum(area(a,b,p)==0 for p in ps) for a,b in combinations(ps,2))==max_collinear
    assert avoided(ps,h)
    for i,q in enumerate(h):
        # An explicit integer cut: L >= 1 removes q alone among lattice
        # sites of Q. Each summand is an inward edge inequality.
        def L(p):
            return area(h[i-1],q,p)+area(q,h[(i+1)%len(h)],p)
        assert L(q)==0 and min(L(z) for z in v if z!=q)>=1
    assert equal(red,blue,ps,False) and equal(red,blue,ps,True)
    if small:
        allsites=fill(h)
        a,b=allsites-set(blue),allsites-set(red)
        assert a!=b and fill(a)==a and fill(b)==b
        assert equal(a,b,ps,False) and equal(a,b,ps,True)
        return len(allsites),len(a),len(b)


def main():
    lean=(ROOT/'Check.lean').read_text()
    for name in ('three','seven','twelve'):
        w=json.loads((ROOT/(name+'.json')).read_text())
        r,b,s=([tuple(p) for p in w[k]] for k in ('red','blue','sources'))
        h=hull(r+b)
        for suffix,pts in zip('RBSV',(r,b,s,h)):
            block=re.search(r'def '+name+suffix+r' : List Pt := (\[.*?\])',lean,re.S)[1]
            assert ast.literal_eval(block)==pts
        if name!='three': assert gp_points(name)==r+b+s
        print(name,switch(r,b,s,name=='three'))
        if name=='three':
            def reflect(P):return [(7-2*x+y,-4+y) for x,y in P]
            print('det -2:',switch(*map(reflect,(r,b,s)),small=True))
            f=fill(r+b)-set(b)
            assert not equal(f,f-{(15,18)},s,False)
            broken=[(r[0][0]+1,r[0][1])]+r[1:]
            assert not equal(broken,b,s,True)
            a=reflect(list(f));print('mapped specimen vs own hull refill',len(a),len(fill(a)))
            for p in s:
                hist=Counter(key(p,t,True) for t in f)
                print([hist[key(p,t,True)] for t in r])
    for path in sorted([*ROOT.glob('box*.json'),ROOT/'occupied10.json']):
        n=int(re.search(r'\d+',path.stem)[0])
        for label,w in json.loads(path.read_text()).items():
            m,mult,mode=label.split('/')
            a,b,s=([tuple(p) for p in w[k]] for k in ('A','B','sources'))
            assert set(a)!=set(b) and fill(a)==set(a) and fill(b)==set(b)
            assert all(0<=t<n for p in a+b for t in p)
            assert equal(a,b,s,False) and len(set(s))==int(m)==len(s)
            assert max(sum(area(p,q,t)==0 for t in s) for p,q in combinations(s,2))==int(mult)
            if mode=='avoid':assert avoided(s,a+b)
            if mode=='exterior':assert not set(s)&set(a+b)
            if mode.isdigit():assert len(set(s)&set(a+b))==int(mode)
        print(path.name,'passed')


if __name__=='__main__':main()
