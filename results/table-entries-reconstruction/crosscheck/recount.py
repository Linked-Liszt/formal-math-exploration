"""Independent censuses. Run under lean/capped.sh -m 6G from the project root."""
from math import factorial
from collections import Counter
from itertools import combinations
from compare import compile_source, here

moment = compile_source(here / "moments.cpp", "moments")
for n in (11, 12):
    slices = [moment(n, i) for i in range(16)]
    assert sum(r[2] for r in slices) == factorial(n)
    assert all(r[3:] == [0, 0] for r in slices)
    print(n, "distinct permutation keys", factorial(n), flush=True)

homometry = compile_source(here / "distances.cpp", "dist")
previous = [0]*11 + [2,6,12,16,37,55,106,160,288,424,740,987,1753,2570,4199,
                     5775,9079,12920,20211]
for n, target in enumerate(previous + [28467,44292,60956,92461]):
    if n < 16:
        fibers = Counter()
        for bits in range(1 << max(0, n-1)):
            points = {0,n} | {i+1 for i in range(n-1) if bits >> i & 1}
            if sorted(points) <= sorted(n-x for x in points):
                fibers[tuple(sorted(abs(a-b) for a,b in combinations(points,2)))] += 1
        answer = sum(m*(m-1)//2 for m in fibers.values())
    else:
        _, _, answer = homometry(n)
    assert answer == target
    print(n, "homometric pairs", answer, flush=True)

ruler = compile_source(here / "ruler.cpp", "ruler")
assert ruler(55)[2] == 0
_,_,found,*marks = ruler(56)
assert found and len(set(marks)) == 20 and max(marks)-min(marks) == 56
assert max(Counter(abs(a-b) for a,b in combinations(marks,2)).values()) == 5
print("ruler", ruler(55), ruler(56), flush=True)

nonograms = compile_source(here / "nonograms.cpp", "nonograms")
prior = [1,4,14,52,210,816,3206,12536,48962,191226,746456,2913544,11371040,
         44376798,173181564,675834086,2637392942,10292179494,40164144690,
         156736057740,611644171812,2386868430698,9314465669046]
for n, expected in enumerate(prior + [36348568007040]):
    row = nonograms(n)
    assert row[1] == expected
    print("nonograms", *row, flush=True)
