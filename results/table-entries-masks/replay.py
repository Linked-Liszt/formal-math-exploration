"""Replay selected groups from fresh or checkpointed scratch. Run via capped.sh.
Requires C++20. The support group additionally needs genbg on PATH or GENBG.
Use ooc.py through this driver, with one scratch directory per replay.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from math import comb, gcd
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
EVEN={56:[*range(20,29)],58:[18,*range(20,28)],60:[*range(18,26),27,28,30],
      62:[20,21,22,24,25,26,30,31]}
THREE={57:list(range(19,27)),63:[18,20,22,23,28,29,30]}

def compile_solver(work,name):
    subprocess.run(['g++','-O3','-std=c++20','-march=native',str(ROOT/(name+'.cpp')),
                    '-o',str(work/name)],check=True)

def checkpoint(file,cmd):
    if not file.exists():
        tmp=file.with_suffix(file.suffix+'.part')
        with tmp.open('w') as f:subprocess.run(cmd,stdout=f,check=True)
        tmp.replace(file)
    line=file.read_text().strip()
    print(file.name,line,flush=True)
    return line

def even(work,v,k):
    for a in range(k//2+1):
        if checkpoint(work/f'{v}.{k}.{a}',[work/'ads',str(v),str(k),str(a)]).startswith('FOUND'):
            return True
    return False

def triples(v,k):
    n=v//3;lo=k*(k-1)//(v-1)
    for a in range(k//3+1):
        for b in range(a,(k-a)//2+1):
            c=k-a-b
            if c>n or not n*lo<=a*b+b*c+c*a<=n*(lo+1):continue
            if 0<=sum(x*(x-1)//2 for x in (a,b,c))-(n//2)*lo<=n//2:yield a,b

def three(work,v,k):
    weights=list(triples(v,k))
    if not weights:
        print(f'{v}.{k} split sums impossible',flush=True)
    def part(a,b,i):
        return checkpoint(work/f'{v}.{k}.{a}.{b}.{i}',
                          [work/'three',str(v//3),str(k),str(a),str(b),str(i),'8'])
    for a,b in weights:
        if v==63:
            # Small row tables permit four chunks inside the one capped replay.
            with ThreadPoolExecutor(4) as pool:
                outcomes=list(pool.map(lambda i:part(a,b,i),range(8)))
            if any(s.startswith('FOUND') for s in outcomes):return True
        else:
            for i in range(8):
                if part(a,b,i).startswith('FOUND'):return True
    return False

def support(work):
    gen=os.environ.get('GENBG') or shutil.which('genbg') or 'nauty-genbg'
    for n in range(2,8):
        chunks=16 if n==7 else 1
        for i in range(chunks):
            p=work/f'mass.{n}.{i}'
            if not p.exists():
                tmp=p.with_suffix(p.suffix+'.part')
                with subprocess.Popen([gen,'-qcd2',str(n),str(n),f'{i}/{chunks}'],stdout=subprocess.PIPE) as g:
                    with tmp.open('w') as f:subprocess.run([work/'support',str(n)],stdin=g.stdout,stdout=f,check=True)
                    if g.wait():raise RuntimeError('genbg failed')
                tmp.replace(p)
            print(n,i,p.read_text().strip(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group',choices=[*map(str,EVEN),*map(str,THREE),'controls','support','ooc','norm'])
    parser.add_argument('work',type=Path)
    args=parser.parse_args()
    work=args.work.resolve();work.mkdir(parents=True,exist_ok=True)
    witnessed=set()
    trial=ROOT/'trial.log'
    if trial.exists():
        for line in trial.read_text().splitlines():
            if ' FOUND ' in line:
                witnessed.add(tuple(map(int,line.split()[0].split('.')[:2])))
    if args.group.isdigit():
        v=int(args.group)
        if v in EVEN:
            compile_solver(work,'ads')
            for k in EVEN[v]:
                if (v,k) not in witnessed:even(work,v,k)
        else:
            compile_solver(work,'three')
            for k in THREE[v]:
                if (v,k) not in witnessed:three(work,v,k)
    elif args.group=='controls':
        compile_solver(work,'ads');compile_solver(work,'three')
        for k,yes in [(15,False),(17,True),(18,True),(19,True)]:
            assert even(work,56,k)==yes
        for k,yes in [(17,False),(18,True)]:
            assert three(work,57,k)==yes
        for k,yes in [(14,False),(15,True)]:
            assert three(work,63,k)==yes
        compile_solver(work,'norm')
        for v,k,yes in [(59,16,False),(59,29,True),(61,16,False),(61,2,True)]:
            out=checkpoint(work/f'control.{v}.{k}',[work/'norm',str(v),str(k),'0','3000000'])
            assert (out.startswith('FOUND') if yes else out.startswith('END'))
    elif args.group=='support':
        compile_solver(work,'support');support(work)
    elif args.group=='ooc':
        compile_solver(work,'ooc')
        for v in [47,67,73,71]:
            subprocess.run([sys.executable,ROOT/'ooc.py',str(v),work],check=True)
    else:
        compile_solver(work,'norm')
        compile_solver(work,'patterns')
        records=[]
        for line in (ROOT/'norm.log').read_text().splitlines():
            label,expected=line.split(' ',1)
            v,k,start,stop=map(int,label.split('.'))
            h=v//2
            w=k*(k-1)%(v-1)//2
            w=min(w,h-w)
            table=work/f'pattern.{v}.{w}'
            if not table.exists():
                tmp=table.with_suffix(table.suffix+'.part')
                with tmp.open('wb') as out:
                    subprocess.run([work/'patterns',str(v),str(w)],stdout=out,check=True)
                total=sum(comb(gcd(h,i),w//(h//gcd(h,i))) for i in range(h) if w%(h//gcd(h,i))==0)//h
                assert tmp.stat().st_size==4*total
                tmp.replace(table)
            records.append((label,expected,[work/'norm',*map(str,(v,k,start,stop)),table]))
        def run_one(record):
            label,expected,cmd=record
            assert checkpoint(work/f'norm.{label}',cmd)==expected,label
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(run_one,records))

if __name__=='__main__':main()
