"""Count cycle covers on their support, then use a complete-graph Laplacian minor."""
from math import comb, factorial
def count(n):
    covers = [1]
    for m in range(1, n+1):
        # Choose the cycle containing the least support label.
        covers.append(sum(comb(m-1, k-1)*(factorial(k-1)//2)*covers[m-k]
                          for k in range(3, m+1, 2)))
    def forest(m):
        return 1 if m==n else m*n**(n-m-1)
    return sum(comb(n,m)*covers[m]*forest(m) for m in range(1,n+1))

for n in (1,2,4,8,16,32,64):
    print(n,count(n))
triangle_pairs = comb(16,6)*comb(5,2)
assert triangle_pairs*6*16**9 == 33018334182113280
