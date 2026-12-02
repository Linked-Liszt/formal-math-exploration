from itertools import product, combinations_with_replacement
for p in range(3,18,2):
    q = (p-1)//2
    for a,b,c in combinations_with_replacement(range(1,q+1),3):
        good = {s for s in product((1,-1),repeat=3)
                if sum(i*j for i,j in zip((a,b,c),s))%p==0}
        expected = set()
        if a+b==c:
            expected.update(((1,1,-1),(-1,-1,1)))
        if a+b+c==p:
            expected.update(((1,1,1),(-1,-1,-1)))
        assert expected == good
print("3.3 PASS all positive-frequency triples at odd p=3..17 (including p>=7).")
