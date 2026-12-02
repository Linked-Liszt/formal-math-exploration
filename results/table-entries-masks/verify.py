"""Quick integer checks. From any directory: python3 verify.py (seconds).
The C++ generators, not their logs, establish exhaustive search coverage;
replay.py runs them independently of these bookkeeping checks.
"""
from ast import literal_eval
from collections import Counter,defaultdict
from itertools import combinations
from math import comb,gcd
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent
def ads(v,k,word):
    if len(word)!=k or len(set(word))!=k or not all(0<=x<v for x in word):return False
    d=Counter((i-j)%v for i in word for j in word if i!=j)
    low,highs=divmod(k*(k-1),v-1)
    return Counter(d[s] for s in range(1,v))==+Counter({low:v-1-highs,low+1:highs})

def orbit_count(n,w,affine):
    fixed=[]
    for u in range(1,n):
        if gcd(u,n)!=1 or (not affine and u!=1):continue
        for t in range(n):
            rem=set(range(n));coeff=[1]+[0]*w
            while rem:
                i=next(iter(rem));length=0
                while i in rem:
                    rem.remove(i);length+=1;i=(u*i+t)%n
                for j in range(w,length-1,-1):coeff[j]+=coeff[j-length]
            fixed.append(coeff[w])
    assert sum(fixed)%len(fixed)==0
    return sum(fixed)//len(fixed)

def masks():
    yes=set();no=set()
    for file in ('ads.log','three.log','58.log','60.log','62.log','63.log','norm.log','trial.log'):
        path=ROOT/file
        if not path.exists():continue
        groups=defaultdict(dict)
        for line in path.read_text().splitlines():
            label,out=line.split(' ',1);v,k,*idx=map(int,label.split('.'))
            groups[v,k][tuple(idx)]=out
            if out.startswith('FOUND'):
                assert ads(v,k,list(map(int,out.split()[1:]))),(v,k)
                yes.add((v,k))
        for (v,k),data in groups.items():
            if (v,k) in yes:continue
            lo=k*(k-1)//(v-1)
            if file=='trial.log':continue
            if file=='norm.log':
                end=0
                for (a,b),out in sorted(data.items()):
                    assert a==end and out.startswith(('END','PART'))
                    m=re.fullmatch(r'(END|PART) ids \[(\d+),(\d+)\) units=(\d+)',out)
                    assert m and int(m[2])==a and int(m[4])==((1<<(v//2))+1)//v
                    end=int(m[3])
                    assert end==b
                    if out.startswith('END'):
                        h=v//2;w=k*(k-1)%(v-1)//2
                        expected=sum(comb(gcd(h,i),w//(h//gcd(h,i))) for i in range(h)
                                     if w%(h//gcd(h,i))==0)//h
                        assert end==expected,(v,k,end,expected)
                        no.add((v,k))
                continue
            if v%2==0:
                assert set(data)=={(a,) for a in range(k//2+1)},(v,k)
                assert all(s.startswith(('cross sum impossible','within sum impossible','exhaust')) for s in data.values())
            else:
                n=v//3;needed=set()
                for a in range(n+1):
                    for b in range(a,n+1):
                        c=k-a-b
                        if not b<=c<=n:continue
                        inside=sum(t*(t-1)//2 for t in (a,b,c))
                        if not n//2*lo<=inside<=n//2*(lo+1):continue
                        if n*lo<=a*b+b*c+c*a<=n*(lo+1):
                            needed.update((a,b,i) for i in range(8))
                if not needed:assert data=={():'split sums impossible'}
                else:assert set(data)==needed and all(s.startswith('exhaust triples=') for s in data.values())
            no.add((v,k))
    dashed={
        54:[21,27],55:[24,25,26],56:range(20,29),57:range(19,28),
        58:[18,*range(20,30)],59:range(18,29),60:[*range(18,26),*range(27,31)],
        61:[18,19,20,22,23,24,26,27,28,29,30],62:range(19,32),63:range(18,31)}
    previous={(54,21),(54,27),(55,24),(55,25),(55,26),(57,27),(58,28),(58,29),
              (60,29),(61,22),(61,28),(61,30),(62,19),(62,23),(62,27),(62,28),
              (62,29),(63,19),(63,21),(63,24),(63,25),(63,26),(63,27)}
    source={(v,k) for v,weights in dashed.items() for k in weights}
    assert len(source)==94 and len(previous)==23 and previous<=source
    assert not yes&no and yes|no==source-previous
    assert orbit_count(28,8,True)==9703 and orbit_count(28,12,False)==1086601
    assert (56,20) in no and (56,21) in yes and (56,22) in yes
    assert not ads(56,21,list(range(21)))
    for a in range(21):
        for b in range(21-a):
            for c in range(21-a-b):
                d=20-a-b-c
                assert max(a*a+b*b+c*c+d*d-111,(a+c)*(b+d)-98,2*(a*c+b*d)-98)>0
    peak={0,1,2,4,9,12,13,16,17,18,19,24,27,29,30,37,43,47,49,51}
    assert len(peak)==20 and max(sum((x+s)%56 in peak for x in peak) for s in range(1,56))==8
    for v in sorted({v for v,k in yes|no}):
        print(v,'yes',sorted(k for p,k in yes if p==v),'no',sorted(k for p,k in no if p==v))
    print('ADS decisions',len(yes),len(no))
    return yes,no

def rows():
    block={0,1,3,9};univ=set(range(13))
    rows=[univ-{(i+j)%13 for j in block} for i in univ]
    assert all(len(r)==9 for r in rows)
    assert all(len(a&b)%2==(i==j) for i,a in enumerate(rows) for j,b in enumerate(rows))
    # Any two distinct meeting pairs can be relabeled as {0,1} and {0,2}.
    pairs=[set(p) for p in combinations(univ,2)]
    family=[p for p in pairs if p&{0,1} and p&{0,2}]
    assert [p for p in family if 0 not in p]==[{1,2}]
    assert sum(0 in p for p in family)==12 and sum(bool(p&{1,2}) for p in family)==3
    print('minimum row weight optimum 9')

def support():
    blocks=Counter({1:1});mass=Counter({1:1});chunks=set()
    for line in (ROOT/'support.log').read_text().splitlines():
        n,r,graphs,accepted,labeled=map(int,line.split())
        assert (n,r) not in chunks and 0<accepted<=graphs
        chunks.add((n,r));blocks[n]+=accepted;mass[n]+=labeled
    assert chunks=={(n,i) for n in range(2,8) for i in range(16 if n==7 else 1)}
    co=[1]+[0]*7;lab=[1]
    for n in range(1,8):
        co=[sum(co[j-i*n]*comb(blocks[n]+i-1,i) for i in range(j//n+1)) for j in range(8)]
        lab.append(sum(comb(n-1,j-1)*comb(n,j)*mass[j]*lab[n-j] for j in range(1,n+1)))
    assert co[1:]==[1,2,6,42,894,62350,13030586]
    assert lab[1:]==[1,3,49,7443,6092721,19989171033,242195084946431]
    print('total support, unlabeled',co[1:],'labeled',lab[1:])

def optical():
    # Independent gap-necklace enumeration of individual translation classes.
    words=0; sizes=Counter(); masks=set()
    for a,b,c in combinations(range(1,71),3):
        gaps=(a,b-a,c-b,71-c)
        if any(gaps>gaps[i:]+gaps[:i] for i in (1,2,3)):continue
        words+=1
        w=(0,a,b,c)
        hist=Counter((x-y)%71 for x in w for y in w if x!=y)
        if max(hist.values())>2:continue
        mask=frozenset(min(j,71-j) for j in hist)
        sizes[len(mask)]+=1;masks.add(mask)
    assert words==13685 and sizes=={4:630,5:2170,6:10850}
    assert Counter(map(len,masks))=={4:560,5:1050,6:5425}
    extra=[{1,2,15,29},{1,11,36,46},{2,8,40,44},{4,22,25,43},{8,15,32,39}]
    covered=set()
    for i,a in enumerate(extra):
        for j,b in enumerate(extra):
            for s in range(47):
                overlap=sum((x+s)%47 in b for x in a)
                if i==j and s:
                    assert overlap<=2
                    if overlap:covered.add(s)
                if i!=j:assert overlap<=1
    assert covered==set(range(1,47))
    for v in (47,67,73,71):
        lines=(ROOT/f'ooc{v}.log').read_text().splitlines()
        used=set();total=perfect=0
        for line in lines[:-1]:
            m=re.fullmatch(r'(\d+) (\[.*\]) (\d+) (\d+)',line)
            assert int(m[1])==v
            units=literal_eval(m[2]);assert not used.intersection(units);used.update(units)
            total+=len(units)*int(m[3]);perfect+=len(units)*int(m[4])
        assert used==set(range(1,v))
        c,p=map(int,lines[-1].split()[1:])
        assert (total,perfect)==((v-1)*c,(v-1)*p)
        if v==47:assert (c,p)==(12215,1278)
        if v==67:assert (c,p)==(59871,24721)
        if v==73:assert (c,p)==(17021,17021)
        if v==71:
            assert (c,p)==(14019989,1910910)
            fixed=defaultdict(Counter);orbit_sizes=defaultdict(Counter)
            for line in (ROOT/'holes71.log').read_text().splitlines():
                u,m,o,num=map(int,line.split());gaps=35-m.bit_count()
                fixed[u][gaps]+=o*num;orbit_sizes[u][gaps]+=o
            for u in (1,70):
                assert [orbit_sizes[u][i] for i in range(4)]==[comb(35,i) for i in range(4)]
            assert [(fixed[1][i]+fixed[70][i]) for i in range(4)]==[
                70*t for t in (1910910,5084430,4625647,2399002)]
        print('OOC',v,c,p)

if __name__=='__main__':
    masks();rows();support();optical()
