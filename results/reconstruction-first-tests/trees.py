"""Tree and ordered tanglegram censuses. A labelled leaf is a single lowercase letter."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
import re

def join(x,y):
    if not x or not y:
        return x or y
    return '('+min(x,y)+max(x,y)+')'

@cache
def children(t):
    i=1
    if t[i]=='(':
        depth=1
        while depth:
            i+=1
            depth+=(t[i]=='(')-(t[i]==')')
    return t[1:i+1],t[i+1:-1]

@cache
def shapes(n):
    if n==1:
        return ('.',)
    return tuple(sorted({join(a,b) for i in range(1,n//2+1)
                         for a in shapes(i) for b in shapes(n-i)}))

@cache
def cards(t,k):
    if k==0: return Counter({'':1})
    if len(t)==1: return Counter({t:1}) if k==1 else Counter()
    a,b=children(t)
    out=Counter()
    for i in range(max(0,k-b.count('.')),min(k,a.count('.'))+1):
        for x,v in cards(a,i).items():
            for y,w in cards(b,k-i).items():
                out[join(x,y)]+=v*w
    return out

def tree_row(n):
    ts=shapes(n)
    prev={}
    threshold={}
    for k in range(1,n+1):
        ds=[cards(t,k) for t in ts]
        for mode in ('set','multi'):
            if mode in threshold:continue
            seen={}
            for t,deck in zip(ts,ds):
                sig=frozenset(deck if mode=='set' else deck.items())
                if sig in seen:
                    prev[mode]=(seen[sig],t)
                    break
                seen[sig]=t
            else:
                threshold[mode]=k
    return len(ts),threshold,prev

@cache
def relabel(t,perm):
    if len(t)==1:return perm[ord(t)-97]
    a,b=children(t)
    return join(relabel(a,perm),relabel(b,perm))

def label(shape,order):
    it=iter(order)
    return re.sub(r'\.',lambda m: next(it),shape)

@cache
def generators(shape,letters):
    if len(shape)==1:return ()
    a,b=children(shape)
    h=a.count('.')
    left,right=letters[:h],letters[h:]
    return (tuple(p+right for p in generators(a,left))
            +tuple(left+p for p in generators(b,right))
            +((right+left,) if a==b else ()))

@cache
def erase(t,index):
    if len(t)==1:return '' if t==index else t
    a,b=children(t)
    return join(erase(a,index),erase(b,index))

@cache
def order(t):
    """Return canonical unlabelled shape and old labels in its new traversal."""
    if len(t)==1:return '.',t
    a,b=sorted(map(order,children(t)))
    return join(a[0],b[0]),a[1]+b[1]

def tangles(n,previous):
    letters='abcdefghijklmnopqrstuvwxyz'[:n]
    representatives={}
    decks=defaultdict(list)
    labelled_right=set()
    for r in shapes(n):
        for p in permutations(letters):
            labelled_right.add(relabel(label(r,letters),''.join(p)))
    for l in shapes(n):
        gens=generators(l,letters)
        lookup={}
        representatives[l]=lookup
        left=label(l,letters)
        transforms=[]
        for c in letters:
            if n==1:break
            reduced,seq=order(erase(left,c))
            transforms.append((reduced,''.join(chr(97+seq.index(z)) if z!=c else '?' for z in letters)))
        for r in sorted(labelled_right):
            if r in lookup:continue
            lookup[r]=r
            queue=[r]
            while queue:
                t=queue.pop()
                for g in gens:
                    u=relabel(t,g)
                    if u not in lookup:
                        lookup[u]=r
                        queue.append(u)
            deck=[]
            for c,(s,p) in zip(letters,transforms):
                u=relabel(erase(r,c),p)
                deck.append((s,previous[s][u]))
            decks[tuple(sorted(deck))].append((l,r))
        assert len(lookup)==len(labelled_right)
    relabel.cache_clear()
    return representatives,decks

if __name__=='__main__':
    import sys
    if sys.argv[1]=='tree':
        for n in range(1,14):
            print(n,tree_row(n),flush=True)
    else:
        previous={}
        for n in range(1,8):
            previous,decks=tangles(n,previous)
            hist=Counter(map(len,decks.values()))
            print(n,sum(h*c for h,c in hist.items()),len(decks),sorted(hist.items()),flush=True)
            sets=Counter()
            for d,group in decks.items():
                sets[frozenset(d)]+=len(group)
            print('set deck signatures and colliding pairs',len(sets),sum(h*(h-1)//2 for h in sets.values()))
            if n==7:
                cater='.'
                for _ in range(1,n):
                    cater=join(cater,'.')
                beyond=sum(l!=cater and order(r)[0]!=cater
                           for group in decks.values() for l,r in group)
                assert beyond==15575
                print('neither side caterpillar',beyond)
            if n==4:
                print('shape blocks',sorted(Counter((l,order(r)[0]) for group in decks.values() for l,r in group).values()))
            if n>=6:
                for d,group in decks.items():
                    if len(group)>1:print('collision',group,d)
