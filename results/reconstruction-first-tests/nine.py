"""Replay the padded ninth-deck extension with the previous referee's code, from repo root.
Invoke via lean/capped.sh -m 6G python3 .../nine.py <fresh scratch directory> 73|75|78.
"""
from pathlib import Path
import subprocess
import sys

s=Path(sys.argv[1])
n=int(sys.argv[2])
assert n in (73,75,78)
s.mkdir(parents=True,exist_ok=True)
r=Path('results/eight-deck-collision/crosscheck')
code=(r/'ladder.cpp').read_text()
def replace(old,new):
    global code
    assert code.count(old)==1
    code=code.replace(old,new)
replace('n>72','n>78')
replace('binom[74]','binom[78]')
if n>=75:
    replace('scaled(i,7,8,j)','scaled(i,5,8,j)')
    replace('scaled(i,(1<<level)-1,1<<level,j)','scaled(i,1,1<<level,j)')
    replace('i%4==1','i%4==3')
    replace('i%8==3','i%8==1')
if n==78:
    # Both lookup tables hold at most 18 trits. Scan 20 trits and
    # restore the peeled odd trit in all three ways after the even join.
    replace('auto mid=even.begin()+even.size()/2;',
            'int peel=others[0].back(); others[0].pop_back(); auto mid=even.begin()+18;')
    replace('tc.matches(ab,[&]', 'for(int z=0;z<3;z++) tc.matches('
            'ab+(z==1?cols[peel]:z==2?-cols[peel]:Sum{}),[&]')
    replace("v[0]='+';", """v[0]='+'; v[peel]=".+-"[z];""")
    # Parallelize independent checkpoint intervals. uint32 group codes
    # remain valid, including the last code of the 20-trit scan.
    replace('for(uint32_t l=0;l<b.size;l+=stride){',
            '#pragma omp parallel for schedule(dynamic) num_threads(3)\n'
            '    for(int shard=0;shard<81;shard++){uint32_t l=shard*stride;')
(s/'ladder.cpp').write_text(code)
def run(*args,**kw):
    subprocess.run(args,check=True,**kw)
run('g++','-fopenmp','-std=c++20','-O3',s/'ladder.cpp','-o',s/'ladder')
shards=s/str(n)
run(s/'ladder',str(n),'9',shards)
run('g++','-std=c++20','-O3',r/'fill.cpp','-o',s/'fill')
size=3**{73:18,75:19,78:20}[n]
stride=(size+80)//81
with (s/'all.txt').open('wb') as out:
    for start in range(0,size,stride):
        out.write((shards/f'{start}.ok').read_bytes())
with (s/'all.txt').open('rb') as inp,(s/'pairs.part').open('wb') as out:
    run(s/'fill','9',stdin=inp,stdout=out)
(s/'pairs.part').replace(s/'pairs')
print('differences',len((s/'all.txt').read_text().splitlines()),'pairs',len((s/'pairs').read_text().splitlines()))
