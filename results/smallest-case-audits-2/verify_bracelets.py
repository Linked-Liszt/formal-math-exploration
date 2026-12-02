from itertools import combinations
from collections import Counter
limit = 26
def coefficients(shifts):
    a = [1]+[0]*limit
    for step in shifts:
        for i in range(step,limit+1):
            a[i] += a[i-step]
    return a
h = [0]*(limit+1)
for offset,factor,denom in ((10,2,(2,4,4)),(10,1,(5,10)),(15,4,(5,10)),
                            (12,1,(6,12)),(18,1,(6,12)),(16,4,(8,8)),(20,4,(20,))):
    for i,c in enumerate(coefficients(denom)[:limit-offset+1]):
        h[i+offset] += c*factor
for n in range(1,limit+1):
    classes = Counter()
    for tail in combinations(range(1,n),4):  # at least one translate contains 0
        a = (0,)+tail
        if any(tuple(sorted(s*(x-y)%n for x in a)) < a for s in (-1,1) for y in a):
            continue
        signature = tuple(sorted(min(y-x,n+x-y) for x,y in combinations(a,2)))
        classes[signature] += 1
    assert sum(c>1 for c in classes.values()) == h[n]
print("4.4 PASS all weight-five bracelets, N=1..26; h[10:21] =",h[10:21])
