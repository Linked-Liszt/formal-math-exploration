"""Placed-base realization test, complete permutations, integer arithmetic."""
from collections import Counter
from itertools import combinations, permutations, product

edges = list(combinations(range(4), 2))
orders = list(permutations(range(6)))
relabeled = [[edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
             for p in permutations(range(4))]
incident = [bool(set(edges[p[0]]) & set(edges[p[5]])) for p in orders]


def classify(word):
    congruent = {tuple(word[i] for i in order) for order in relabeled}
    fails = ambiguous = False
    for order, test in zip(orders, incident):
        trial = tuple(word[i] for i in order)
        a,b,c,d,e,f = trial
        # Put vertex 0 at (0,0), vertex 1 at (2a,0) after rescaling
        # every length by 2 sqrt(a). Vertex 2 then has abscissa a+b-d.
        x, z = a+b-d, a+c-e
        y2, w2 = 4*a*b-x*x, 4*a*c-z*z
        twice_yw = (x-z)**2+y2+w2-4*a*f
        if twice_yw**2 == 4*y2*w2:
            fails |= test
            ambiguous |= y2>=0 and w2>=0 and trial not in congruent
    return ambiguous, fails, fails or len(set(word))<6


def census(side):
    histogram = Counter()
    for points in combinations(product(range(side),repeat=2),4):
        histogram[tuple(sum((a-b)**2 for a,b in zip(points[i],points[j]))
                        for i,j in edges)] += 1
    total = [0]*3
    distinct = distinct_ambiguous = 0
    for word,weight in histogram.items():
        flags = classify(word)
        if len(set(word)) == 6:
            assert flags[0] == flags[1]
            distinct += weight
            distinct_ambiguous += weight*flags[0]
        for j,flag in enumerate(flags):
            total[j] += weight*flag
    print(side,sum(histogram.values()),total,distinct,distinct_ambiguous,flush=True)
    return total


if __name__ == '__main__':
    assert classify((1,1,2,2,1,1)) == (False, True, True)  # square
    assert classify((1,9,10,4,5,1)) == (False, False, True)
    assert census(4)==[398,1534,1748]
    assert census(5)==[2210,9068,10450]
    assert census(7)==[26012,109496,128004]
    assert census(6)==[8594,35583,41441]
