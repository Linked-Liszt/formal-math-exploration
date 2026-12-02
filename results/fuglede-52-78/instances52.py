"""Produce the final row-lift inputs. The fixed axes are released in axes52.json."""
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
def cases():
    orbits=set(combinations(range(13),9))
    masks=[]
    while orbits:
        r=min(orbits)
        orbit={tuple(sorted((a*x+b)%13 for x in r)) for a in range(1,13) for b in range(13)}
        assert orbit<=orbits
        orbits-=orbit
        masks.append(r)
    assert len(masks)==7
    seen=set()
    for name,i,s in json.loads((HERE/'axes52.json').read_text()):
        assert 0<=s<=13 and (name,i) not in seen
        seen.add((name,i))
        r=json.loads((HERE/'census'/(name+'.json')).read_text())['affine_classes'][i]
        assert r['fiber']==1
        g=bytes.fromhex(r['grid'])
        lines=[tuple(x for x in range(13) if g[13*t+x if s==13 else 13*x+(s*x+t)%13])
               for t in range(13)]
        assert sum(map(len,lines))==52
        body=''.join(' '.join(map(str,(len(xs),*xs)))+'\n' for xs in lines)
        for j,mask in enumerate(masks):
            yield f'{name}-{i}',j, str(sum(1<<a for a in mask))+'\n'+body
    boolean={(path.stem,i) for path in (HERE/'census').glob('model-*.json')
             for i,r in enumerate(json.loads(path.read_text())['affine_classes']) if r['fiber']==1}
    assert len(seen)==47 and seen==boolean

if __name__=='__main__':
    import argparse
    import subprocess
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    args=parser.parse_args()
    from lift_control import planted_rows, candidates
    for _,control in candidates(planted_rows()):
        out=subprocess.run([args.binary,'--first'],input=control,text=True,capture_output=True,check=True)
        if out.stdout.split()[0]=='finished' and out.stdout.split()[2]=='1':
            break
    else:
        raise ValueError('no geometric lift of the planted quotient')
    count=0
    depths=[]
    for name,j,instance in cases():
        out=subprocess.run([args.binary],input=instance,text=True,capture_output=True,check=True)
        tag,tests,leaves,point_tests,depth=out.stdout.split()
        assert tag=='finished' and int(leaves)==0
        count+=1
        depths.append(int(depth))
    assert [depths.count(j) for j in (0,1,2)]==[228,91,10]
    print(f'{count} complete geometric lift tests, zero completions.')
