"""Exact cyclic Patterson data, Definition 2.1 including its diagonal convention."""
from collections import Counter
from itertools import product
from random import Random

def partition(word):
    n = len(word)
    bins = Counter()
    for i,a in enumerate(word):
        for j in range(i,n):
            b = word[j]
            bins[min(a,b),max(a,b), min(j-i,n-j+i)] += 1
    return tuple(sorted(bins.items()))

def correlation(word,values):
    signal = [values[i] for i in word]
    return tuple(sum(x*signal[(i+t)%len(word)] for i,x in enumerate(signal))
                 for t in range(len(word)))

def match(f, g, forward, backward):
    assert forward.setdefault(f,g) == g and backward.setdefault(g,f) == f

def alphabet_test(k,max_n,sparse=False,binary=False):
    rng = Random(432+k)
    for n in range(1,max_n+1):
        # Distinct sums of two exponents. Digits encode unordered monomial coefficients.
        values = [(2*n+1)**(3**j) for j in range(k)]
        if sparse:
            values[0] = 0
        random_values = rng.sample(range(10000,1000000),k)
        if sparse:
            random_values[0] = 0
        forwards = [{} for _ in range(4)]
        backwards = [{} for _ in range(4)]
        for word in product(range(k),repeat=n):
            h = partition(word)
            keys = [correlation(word,values),correlation(word,random_values)]
            if binary:
                keys += [tuple((t,c) for (a,b,t),c in h if a==b==v) for v in (0,1)]
            for i,key in enumerate(keys):
                match(h,key,forwards[i],backwards[i])
