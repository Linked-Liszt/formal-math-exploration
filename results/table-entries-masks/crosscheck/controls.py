"""Instrument ONLY scratch copies of the submitted solvers to recover specific
published examples. Pass workdir and pdftotext -layout of Machina Appendix A.
The unmodified primality, pruning, orbit generation and lag checks are retained.
"""
from math import gcd
from pathlib import Path
import os,re,struct,subprocess,sys
from audit import valid
src=Path(__file__).resolve().parents[1]
work=Path(sys.argv[1]).resolve()
paper=Path(sys.argv[2]).read_text().split('Appendix A. The witnesses')[-1]
def compile_sources():
    header=r'''
#include <unordered_set>
#include <fstream>
#include <cstdint>
std::unordered_set<uint64_t> read_set(const char* file){
    std::unordered_set<uint64_t> s;std::ifstream in(file);uint64_t x;
    while(in>>x)s.insert(x);
    return s;
}
auto goal=read_set("goal"),first_row=read_set("row");
'''
    for name in ('ads','three','norm'):
        body=(src/f'{name}.cpp').read_text()
        def replace(a,b):
            nonlocal body
            assert body.count(a)==1
            body=body.replace(a,b)
        if name=='ads':
            replace('Key p;', 'if(!first_row.count(a))continue; Key p;')
            replace('if(ok){','''if(ok){
              uint64_t candidate=0;
              for(int j=0;j<2*n;j++)if((j%2?v:a)>>(j/2)&1)candidate|=uint64_t(1)<<j;
              if(!goal.count(candidate))continue;''')
        if name=='three':
            replace('for(const auto &y:B)','if(first_row.count(A[i].mask))for(const auto &y:B)')
            replace('if(ok){\n                            std::cout','if(ok && goal.count(mask)){\n                            std::cout')
        if name=='norm':
            replace('std::cout<<"FOUND";','if(!goal.count(mask))return false;std::cout<<"FOUND";')
        cpp=work/f'obs-{name}.cpp';cpp.write_text(header+body)
        subprocess.run(['g++','-O3','-march=native','-std=c++20',cpp,'-o',work/f'obs-{name}'],check=True)
def bits(points):return sum(1<<x for x in points)
def run(v,k,w):
    assert valid(v,k,w)
    orbit={tuple(sorted((u*x+t)%v for x in w)) for t in range(v) for u in range(1,v) if gcd(u,v)==1}
    (work/'goal').write_text(''.join(f'{bits(d)}\n' for d in orbit))
    if v in (59,61):
        from collections import Counter
        lo,r=divmod(k*(k-1),v-1)
        h=Counter((x-y)%v for x in w for y in w)
        # Canonical rare set among all images with color 1 occupied.
        rare=[s for s in range(1,v//2+1) if h[s]==lo+(r<=v-1-r)]
        pats=[{min(t*u%v,-t*u%v) for t in rare} for u in range(1,v)]
        pattern=min(bits(t-1 for t in pat) for pat in pats if not pat or 1 in pat)
        (work/'pat').write_bytes(struct.pack('=I',pattern))
        args=['norm',v,k,0,1,'pat']
    else:
        m=2 if v%2==0 else 3
        split=sorted(sum(x%m==j for x in w) for j in range(m))
        rows=set()
        for d in orbit:
            if [sum(x%m==j for x in d) for j in range(m)]!=split:continue
            rows.add(bits((x%(v//3) if v==57 else x//m) for x in d if x%m==0))
        (work/'row').write_text(''.join(f'{i}\n' for i in rows))
        args=['ads',v,k,split[0]] if m==2 else ['three',v//3,k,*split[:2],0,1]
    out=subprocess.check_output([work/('obs-'+args[0]),*map(str,args[1:])],cwd=work,text=True).strip().split()
    assert out[0]=='FOUND' and tuple(map(int,out[1:])) in orbit
    print(v,k,'recovered',*out[1:],flush=True)
def classical():
    for p in (59,61):
        assert len({pow(2,j,p) for j in range(p-1)})==p-1
        qr={j*j%p for j in range(1,p)}
        mask=[j for j in range(p-1) if (1+pow(2,j,p))%p not in qr|{0}]
        run(p-1,len(mask),mask)
    run(59,29,sorted({j*j%59 for j in range(1,59)}))
    run(61,15,sorted({pow(j,4,61) for j in range(1,61)}))
if __name__=='__main__' and len(sys.argv)>3:
    classical()
elif __name__=='__main__':
    compile_sources()
    data=re.findall(r'\((\d+), (\d+), \d+, \d+\)′?\s+(?:\d+|—)\s*\{([\d,\s]+)\}',paper)
    assert len(data)==19
    for v,k,s in data:run(int(v),int(k),list(map(int,s.split(','))))
    classical()
