from exact import mul, conj, Random, sample
from colors import partition
def lag(x,t):
    return tuple(map(sum,zip(*(mul(z,conj(x[(i+t)%len(x)])) for i,z in enumerate(x)))))
for n in (1,2):
    x = sample(Random(n),n)
    assert all(lag(x,t)[1]==0 for t in range(n))
x = [(0,0),(1,0),(0,1)]
y = [x[-i] for i in range(3)]
assert partition((0,1,2)) == partition((0,2,1))
assert lag(x,1)==(0,-1) and lag(y,1)==(0,1)
for seed in range(10):
    z = sample(Random(seed),3)
    assert lag(z,1)[1] != 0
print("Remark 4.1 FAIL for three complex letters, N=3: lag 1 is -i versus +i.")
