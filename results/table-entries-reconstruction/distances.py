"""One weight per checkpoint. Run under capped.sh; see README."""
import sys
from replay import row

PUBLISHED = [0]*11 + [2,6,12,16,37,55,106,160,288,424,740,987,1753,2570,
                    4199,5775,9079,12920,20211]

def census(n):
    total = candidates = pairs = 0
    witness = None
    for w in range(2,n+2):
        visited, ties, equal, left, right = row("homometry",(n,w))
        total += visited
        candidates += ties
        pairs += equal
        if equal and witness is None:
            witness = [left,right]
    if n:
        assert 2*total == 2**(n-1)+2**(n//2)
    if n < len(PUBLISHED):
        assert pairs == PUBLISHED[n]
    print(n,total if n else 1,candidates,pairs,witness,flush=True)

if __name__ == "__main__":
    for arg in sys.argv[1:]:
        census(int(arg))
