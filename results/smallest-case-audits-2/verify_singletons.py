from itertools import permutations
from colors import partition, match
for n in range(1,8):
    for k in range(n+1):
        f,b = {},{}
        for sites in permutations(range(n),k):
            word = [0]*n
            for label,j in enumerate(sites,1):
                word[j] = label
            orbit = min(tuple((s*j+t)%n for j in sites) for s in (1,-1) for t in range(n))
            match(partition(word),orbit,f,b)
print("5.5 PASS labelled singleton partitions N=1..7, K=0..N.")
