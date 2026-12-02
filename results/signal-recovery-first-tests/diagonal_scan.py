"""Rebuild the 16 integer fibres with msolve; independently apply Sturm to its eliminant."""
import ast
import re
from math import gcd
from pathlib import Path
import subprocess
import sys
from diagonal_system import array, system


def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        g=gcd(*a)
        return [v//g for v in a]
    return []


def real_root_count(p):
    a=primitive(p[:])
    b=primitive([i*c for i,c in enumerate(a)][1:])
    signs=[]
    while b:
        signs.append(((-1)**(len(a)-1)*(1 if a[-1]>0 else -1),1 if a[-1]>0 else -1))
        remainder=a[:]
        while len(remainder)>=len(b):
            q=remainder[-1]*(1 if b[-1]>0 else -1)
            r=[c*abs(b[-1]) for c in remainder]
            k=len(r)-len(b)
            for i,c in enumerate(b):
                r[i+k]-=q*c
            remainder=primitive(r)
        a,b=b,[-v for v in remainder]
    assert len(a)==1, "multiple root"
    signs.append((1 if a[-1]>0 else -1,)*2)
    variations=[sum(s[i]!=t[i] for s,t in zip(signs,signs[1:])) for i in (0,1)]
    return variations[0]-variations[1]


def solve(exe, folder, seed, field, chart):
    stem=folder/f'seed{seed}-{field}-{chart}'
    words=list(system(array(seed),field,chart))
    if chart=='schur':
        # Redundant all-minor equations accelerate F4 in the saturated chart.
        words[-1]+= ',\n'+list(system(array(seed),field))[-1]
    inp,out=stem.with_suffix('.in'),stem.with_suffix('.out')
    inp.write_text('\n'.join(words))
    result=subprocess.run([exe,'-t','1','-P','1','-v','1','-f',str(inp),'-o',str(out)],
                          text=True,capture_output=True,check=True)
    log=result.stdout+result.stderr
    stem.with_suffix('.log').write_text(log)
    return out.read_text(),log


def scan(exe,folder):
    folder.mkdir(exist_ok=True,parents=True)
    expected=[18,12,8,16,12,18,16,14,10,18,12,14,8,12,14,16]
    for seed,count in enumerate(expected):
        _,log=solve(exe,folder,seed,65521,'schur')
        assert re.search(r'degree of ideal\s+42\b',log)
        text,log=solve(exe,folder,seed,0,'all')
        assert re.search(r'deg. sqfr. elim. pol.\s+42\b',log)
        line=next(l for l in text.splitlines() if l.startswith('[[42,'))
        f=ast.literal_eval(line[1:].rstrip(',').strip())[1]
        assert real_root_count(f)==count
        boundary,_=solve(exe,folder,seed,0,'boundary')
        assert re.sub(r'\s','',boundary) in ('[-1]:','[0,[-1]]:'),boundary[:200]
        print(seed,42,count,flush=True)


if __name__=='__main__':
    scan(sys.argv[1],Path(sys.argv[2]))
