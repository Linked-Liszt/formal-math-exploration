"""Blind original-binary controls on all shaded Figure 1 cells at 56..63, k>=14.
Prime cases try an initial canonical-pattern prefix. If necessary, discover a
word by swaps and feed its normalized lag pattern through the norm fiber.
"""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import re,struct,subprocess,sys
from audit import valid
work=Path(sys.argv[1]).resolve()
src=Path(__file__).resolve().parents[1]
html=Path(sys.argv[2]).read_text()
shade={(63-round(float(y)/11.811),round(float(x)/23.622))
       for x,y in re.findall('fill="#BFBFBF"><path d="M ([.0-9]+) ([.0-9]+) M',html)}
def cmd(name,*args):
    return subprocess.check_output([work/name,*map(str,args)],text=True).strip()
def search(v,k,yes):
    if v%2==0:
        for a in range(k//2+1):
            out=cmd('ads',v,k,a)
            if out.startswith('FOUND'):return out
    elif v%3==0:
        n=v//3
        for a,b,c in combinations_with_replacement(range(n+1),3):
            if a+b+c!=k:continue
            out=cmd('three',n,k,a,b,0,1)
            if out.startswith('FOUND'):return out
    else:
        out=cmd('norm',v,k,0,50 if yes else 10000000)
        if out.startswith('FOUND'):return out
        if not yes:
            assert out.startswith('END');return out
        for batch in range(500):
            hit=cmd('trial',v,k,batch,250)
            if hit.startswith('FOUND'):break
        assert hit.startswith('FOUND'),(v,k)
        sites=list(map(int,hit.split()[1:]))
        h=Counter((x-y)%v for x in sites for y in sites)
        lo,r=divmod(k*(k-1),v-1)
        rare=[s for s in range(1,v//2+1) if h[s]==lo+(2*r<=v-1)]
        patterns=[{min(u*t%v,-u*t%v) for t in rare} for u in range(1,v)]
        p=min(sum(1<<(d-1) for d in x) for x in patterns if not x or 1 in x)
        (work/'guided').write_bytes(struct.pack('=I',p))
        print('guided norm by discovered pattern',v,k,flush=True)
        return cmd('norm',v,k,0,1,work/'guided')
    return 'exhaust'
for name in ['ads','three','norm','trial']:
    subprocess.run(['g++','-std=c++20','-O3','-march=native',src/(name+'.cpp'),'-o',work/name],check=True)
control={(v,k) for v,k in shade if 56<=v<=63 and k>=14}
empty={(56,15),(57,17),(58,17),(59,16),(60,14),(61,16),(62,18),(63,14)}
assert not empty&shade
for v,k in sorted(control|empty):
    path=work/f'blind-{v}-{k}'
    if path.exists():out=path.read_text()
    else:
        out=search(v,k,(v,k) in control)
        assert out.startswith('FOUND')==((v,k) in control),(v,k,out)
        if out.startswith('FOUND'):assert valid(v,k,list(map(int,out.split()[1:])))
        path.write_text(out)
    print(v,k,out,flush=True)
