from collections import Counter
from itertools import product,combinations
from pathlib import Path
import json, os, subprocess
D=Path(__file__).resolve().parents[1]
W=Path(os.environ['TMPDIR'])
def masks():
    sets={min(tuple(sorted((a*x+b)%13 for x in s)) for a,b in product(range(1,13),range(13)))
          for s in combinations(range(13),9)}
    return [sum(1<<x for x in m) for m in sorted(sets)]
def payload(mask,rows):
    return str(mask)+'\n'+'\n'.join(' '.join(map(str,[len(xs),*xs])) for xs in rows)+'\n'
def clauses(file,header):
    lines=file.read_text().splitlines()
    if header: lines=lines[1:]
    return Counter(tuple(sorted(map(int,line.split()[:-1]))) for line in lines)
def main():
    ms=masks();assert len(ms)==7
    cases=[]
    for name,i,axis in json.loads((D/'axes52.json').read_text()):
        g=bytes.fromhex(json.loads((D/'census'/(name+'.json')).read_text())['affine_classes'][i]['grid'])
        rows=[[] for _ in range(13)]
        for k,c in enumerate(g):
            if c:
                assert c==1
                x,y=divmod(k,13);t=x if axis==13 else (y-axis*x)%13
                rows[t].append(y if axis==13 else x)
        manifest=json.loads((D/'certificates'/f'lift-{name}-{i}.json').read_text())
        for j,m in enumerate(ms):cases.append((name,i,j,payload(m,rows),manifest[j]['stats']))
    groups=[[c for c in cases if c[4][2]==d and sum(c[4][:2])] for d in range(3)]
    selected=[c[:3] for group,n in zip(groups,(10,9,1)) for c in sorted(group,key=lambda c:c[4][-1])[:n]]
    total=Counter(); checked=0
    for name,i,j,data,stats in cases:
        cmd=[W/'indlift']
        test=(name,i,j) in selected
        if test:cmd.append(W/'mine.body')
        counts=list(map(int,subprocess.check_output(cmd,input=data,text=True).split()))
        assert counts==stats[:4],(name,i,j,counts,stats)
        total.update(dict(cuts=counts[0],live=counts[1],empty=int(not sum(counts[:2]))))
        if test:
            src=W/'compare.cnf'
            subprocess.run([W/'clauses',src],input=data,text=True,check=True,stdout=subprocess.DEVNULL)
            assert clauses(src,True)==clauses(W/'mine.body',False)
            checked+=1
        if j==6: print(name,i,checked,total,flush=True)
    assert checked==20
if __name__=='__main__':main()
