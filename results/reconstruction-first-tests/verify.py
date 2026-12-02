"""Standalone, standard library. Literal witness tests and a second full tree census."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

def traces(w):
    return Counter(''.join(w[i] for i in subset) for k in range(len(w)+1)
                   for subset in combinations(range(len(w)),k))

def tv(u,v):
    assert len(u)==len(v) and u!=v and set(u+v)<={'0','1'}
    a,b=traces(u),traces(v)
    return Fraction(sum((a-b).values()),2**len(u))

# Tuple trees use () for an unlabelled leaf and str for a labelled leaf.
def node(a,b):
    return tuple(sorted([a,b]))

def grow(t):
    if t==():yield ((),())
    else:
        a,b=t
        for u in grow(a):yield node(u,b)
        for u in grow(b):yield node(a,u)

@cache
def deletes(t):
    if not t:return Counter({None:1})
    a,b=t
    out=Counter()
    for x,other in ((a,b),(b,a)):
        for u,c in deletes(x).items():
            out[other if u is None else node(u,other)]+=c
    return out

def tree_check():
    shapes={()}
    expected=[(1,1,1),(1,1,1),(1,1,1),(2,4,4),(3,5,4),(6,5,4),(11,6,4),
              (23,7,5),(46,8,6),(98,8,6),(207,10,6),(451,10,6),(983,10,6)]
    for n,target in enumerate(expected,1):
        if n>1:shapes={u for t in shapes for u in grow(t)}
        decks=[Counter({t:1}) for t in shapes]
        low=[n,n]
        for k in range(n,0,-1):
            if len({frozenset(d) for d in decks})==len(shapes):low[0]=k
            if len({frozenset(d.items()) for d in decks})==len(shapes):low[1]=k
            if k==1:break
            next_decks=[]
            for d in decks:
                e=Counter()
                for t,v in d.items():
                    for u,c in deletes(t).items():e[u]+=v*c
                divisor=n-k+1
                assert all(x%divisor==0 for x in e.values())
                e=Counter({t:x//divisor for t,x in e.items()})
                assert sum(e.values())==comb(n,k-1)
                next_decks.append(e)
            decks=next_decks
        assert (len(shapes),*low)==target

def restriction(t,keep):
    if isinstance(t,str):return t if t in keep else None
    a,b=(restriction(v,keep) for v in t)
    return (a,b) if a and b else a or b

def encode(t,labels):
    if isinstance(t,str):return labels[t]
    return '('+''.join(sorted(encode(v,labels) for v in t))+')'

def tangle(l,r,keep):
    a,b=restriction(l,keep),restriction(r,keep)
    def code(p):
        labels=dict(zip(keep,p))
        return encode(a,labels),encode(b,labels)
    return min(code(p) for p in permutations('abcdef'[:len(keep)]))

def literal_witnesses():
    assert tv('0000010000','0000100000')==Fraction(63,512)
    for x,y,d in [('00000010000','00000100000',Fraction(63,512)),
                  ('00000100001','00001000001',Fraction(63,512)),
                  ('000000100000','000001000000',Fraction(231,2048)),
                  ('0000000100000','0000001000000',Fraction(231,2048)),
                  ('0000001000001','0000010000001',Fraction(231,2048)),
                  ('00000001000000','00000010000000',Fraction(429,4096)),
                  ('000000001000000','000000010000000',Fraction(429,4096)),
                  ('000000010000001','000000100000001',Fraction(429,4096))]:
        assert tv(x,y)==d
    assert tv('00000010000','00001000000')>Fraction(63,512)
    # Clifton et al., tree Figure 3 (caterpillar vs balanced four-leaf counts).
    leaf=()
    cherry=node(leaf,leaf)
    triple=node(leaf,cherry)
    cater4=node(leaf,triple)
    balanced=node(cherry,cherry)
    assert sorted((deletes(t)[cater4],deletes(t)[balanced])
                  for t in (node(leaf,cater4),node(leaf,balanced),node(cherry,triple)))==[(2,3),(4,1),(5,0)]
    u,v,w=node(leaf,cater4),node(leaf,balanced),node(cherry,triple)
    six=[node(leaf,t) for t in (u,v,w)]+[node(cherry,t) for t in (cater4,balanced)]+[node(triple,triple)]
    seven=([node(leaf,t) for t in six]+[node(cherry,t) for t in (u,v,w)]
           +[node(triple,t) for t in (cater4,balanced)])
    names=dict(zip(six,'PQRSTH'))
    hand=['P','PQ','PQR','PRS','QRT','RH','PS','QST','RST','SH','TH']
    assert all({names[t] for t in deletes(shape)}==set(expected) for shape,expected in zip(seven,hand))
    # Figure 5 in the tanglegram paper: both constituent shapes are caterpillars.
    def cater(a,b,c,d,e):return (a,(b,(c,(d,e))))
    left=cater(*'abcde')
    r1,r2=cater(*'dceab'),cater(*'debac')
    def five_cards(r):
        return Counter(tangle(left,r,s) for s in combinations('abcde',4))
    assert five_cards(r1)==five_cards(r2)
    assert tangle(left,r1,'abcde')!=tangle(left,r2,'abcde')
    l=(('a',('b','c')),('d',('e','f')))
    def right(i,j):return ('b',('e',((i,'d'),(j,'f'))))
    def cards(r):
        return Counter(tangle(l,r,s) for s in combinations('abcdef',5))
    r,u=right('a','c'),right('c','a')
    assert tangle(l,r,'abcdef')!=tangle(l,u,'abcdef') and cards(r)==cards(u)
    assert cards(('a',('b',(('c','d'),('e','f')))))!=cards(r)
    a=((((('a','b'),'c'),('d','e')),'f'),'g')
    b=((((('a','b'),'c'),'d'),('e','f')),'g')
    def set_cards(t,k):
        return {encode(restriction(t,s),dict.fromkeys(s,'.')) for s in combinations('abcdefg',k)}
    assert set_cards(a,7)!=set_cards(b,7) and set_cards(a,5)==set_cards(b,5)
    assert set_cards(a,6)!=set_cards(b,6)

def nine_upper():
    w='1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110'
    assert len(w)==109 and w!=w[::-1]
    def coefficient(word,pattern):
        ways=[1]+[0]*len(pattern)
        for bit in word:
            for j in range(len(pattern),0,-1):
                if pattern[j-1]==bit:ways[j]+=ways[j-1]
        return ways[-1]
    for t in range(512):
        pattern=f'{t:09b}'
        assert coefficient(w,pattern)==coefficient(w[::-1],pattern)

if __name__=='__main__':
    literal_witnesses()
    tree_check()
    nine_upper()
    print('literal witnesses, negative controls and independent tree rows 1–13 and nine-deck witness at 109 passed')
