"""Check witnesses, then exhaust the five wide prime searches, in bounded chunks.
Invoke through capped.sh from the repository root. Supply a fresh scratch directory."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from math import gcd,comb
import ast,re,struct,subprocess,sys
from audit import valid
r=Path(__file__).resolve().parent
w=Path(sys.argv[1]).resolve()
w.mkdir(parents=True,exist_ok=True)
for name in ('patterns','fibers'):
    subprocess.run(['g++','-O3','-march=native','-std=c++20',r/(name+'.cpp'),'-o',w/name],check=True)
for v,k,listed in re.findall(r': maskOK (59|61) (\d+) (\[[0-9,]+\])',(r.parent/'Check.lean').read_text()):
    v,k=int(v),int(k);sites=set(ast.literal_eval(listed))
    lo,rem=divmod(k*(k-1),v-1)
    rare=sum(1<<(s-1) for s in range(1,v//2+1)
             if sum((x+s)%v in sites for x in sites)==lo+(2*rem<=v-1))
    f=w/'control-pattern';f.write_bytes(struct.pack('=I',rare))
    hit=subprocess.check_output([w/'fibers',str(v),str(k),f,'0','1'],text=True).split()
    assert hit[0]=='FOUND' and valid(v,k,[x for x in range(v) if int(hit[1])>>x&1])
    print('control',v,k,flush=True)
for v,k in [(59,23),(61,26),(59,26),(61,24),(59,21)]:
    h=v//2; high=k*(k-1)%(v-1)//2
    f=w/f'patterns-{v}-{k}'
    with f.open('wb') as out:
        subprocess.run([w/'patterns',str(v),str(min(high,h-high))],stdout=out,check=True)
    total=f.stat().st_size//4
    rare=min(high,h-high)
    expected=sum(comb(gcd(h,i),rare//(h//gcd(h,i))) for i in range(h)
                 if rare%(h//gcd(h,i))==0)//h
    assert total==expected
    def task(start):
        stop=min(total,start+512)
        file=w/f'done-{v}-{k}-{start}'
        if not file.exists():
            value=subprocess.check_output([w/'fibers',str(v),str(k),f,str(start),str(stop)],text=True)
            assert value.strip()==f'exhaust {start} {stop}',value
            file.write_text(value)
        assert file.read_text().strip()==f'exhaust {start} {stop}'
        return stop-start
    with ThreadPoolExecutor(max_workers=3) as pool:
        n=sum(pool.map(task,range(0,total,512)))
    assert n==total
    print('exhaust',v,k,total,flush=True)
