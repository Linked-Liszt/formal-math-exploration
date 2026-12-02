"""Direct class enumeration for the discrepant length-47 validation cell.
Optionally compare with the authors' oc47.txt (one 15-integer line per code).
Memory below 200 MB. Does not use the main solver or Burnside.
"""
from itertools import combinations
from pathlib import Path
import sys

P=47
FULL=(1<<P)-1
COLORS=(1<<(P//2))-1
def bits(points):
    return sum(1<<x for x in points)

def centered(w):
    mean=sum(w)*pow(4,-1,P)%P
    return bits((x-mean)%P for x in w)

def shift(x,d):
    return ((x<<d)&FULL)|(x>>(P-d))

def main():
    rows=[];support=[]
    for w in combinations(range(P),4):
        if sum(w)%P:continue
        m=bits(w)
        hist=[(m&shift(m,s)).bit_count() for s in range(1,P//2+1)]
        if max(hist)>2:continue
        rows.append(w)
        support.append(bits(i for i,c in enumerate(hist) if c))
    index={bits(w):i for i,w in enumerate(rows)}
    images=[[index[bits(u*x%P for x in w)] for w in rows] for u in range(1,P)]
    def orbit(code):
        return {tuple(sorted(perm[i] for i in code)) for perm in images}

    # The least available color is the least color in its assigned word.
    by_color=[[[i for i,m in enumerate(support)
                if m&-m==1<<d and m.bit_count()<=4+slack] for slack in range(4)]
              for d in range(P//2)]
    seen=set();reps=set();perfect=set()
    def search(avail,chosen,covered):
        needed=5-len(chosen)
        if needed==0:
            key=tuple(sorted(chosen))
            if key not in seen:
                orb=orbit(key);seen.update(orb)
                rep=min(orb);reps.add(rep)
                if covered==COLORS:perfect.add(rep)
            return
        slack=avail.bit_count()-4*needed
        if slack<0:return
        bit=avail&-avail
        if avail.bit_count()>4*needed:search(avail^bit,chosen,covered)
        for i in by_color[bit.bit_length()-1][slack]:
            m=support[i]
            if m&avail==m:
                search(avail^m,chosen+(i,),covered|m)
    assert min(m.bit_count() for m in support)==4
    # Five words on 23 colors force a four-color word. Use a common unit
    # to send one such word to its orbit representative, then restore
    # every remaining word choice and deduplicate the finished codes.
    anchors={min(perm[i] for perm in images) for i,m in enumerate(support) if m.bit_count()==4}
    for i in sorted(anchors):search(COLORS^support[i],(i,),support[i])
    print('direct unit orbits',len(reps),'perfect',len(perfect),'translation-normalized codes',len(seen))
    assert (len(reps),len(perfect),len(seen))==(12215,1278,525619)
    if len(sys.argv)==2:
        archive=set()
        for line in Path(sys.argv[1]).read_text().splitlines():
            values=line.split()
            if len(values)!=15 or not all(x.isdecimal() for x in values):continue
            t=list(map(int,values))
            code=tuple(index[centered([0,*t[i:i+3]])] for i in range(0,15,3))
            rep=min(orbit(code))
            assert rep in reps and rep not in archive
            archive.add(rep)
        missing=reps-archive
        print('archive distinct',len(archive),'archive perfect',len(archive&perfect),'missing',len(missing))
        assert len(archive)==12214 and len(missing)==1 and missing<=perfect
        for rep in missing:print('missing centered words',*[rows[i] for i in rep])
if __name__=='__main__':main()
