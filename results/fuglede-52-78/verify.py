"""Run from any working directory, Python 3, standard library, about 15 seconds."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import lzma
import json
import subprocess
import sys
from coupling import check as check_coupling
from projections import BAD_MASKS, grids, audit
from rows import classify

HERE=Path(__file__).resolve().parent
OLDER=HERE.parent/'fuglede-three-dim'

def profiles_with_height(m,d,h):
    return [c for j in range(1,d+1) for raw in product(range(13),repeat=j) if raw[-1]
            for c in [raw[:-1]+(0,raw[-1])]
            if (lambda n: sum(n)==13*m and max(n)<=h)(
                [sum(a*x**i for i,a in enumerate(c))%13 for x in range(13)])]

def small_heights():
    # Enumerate normalized candidates at bounded height with an independently
    # implemented interpolation algorithm from the previous repository run.
    # Its module imports a different projections.py, so use a fresh interpreter.
    for k,h,m in [(8,7,4),(9,7,4),(10,10,6)]:
        p=subprocess.run([sys.executable,'-B',str(OLDER/'profiles.py'),str(k),str(h),
                          '--m',str(m),'--all'],check=True,capture_output=True,text=True)
        counts=[int(row.rsplit(' ',1)[1]) for row in p.stdout.splitlines()]
        assert counts==[0]*{8:5,9:3,10:3}[k]
    # At mass 52 constant zero may lift to thirteen. Check arbitrary affine
    # profiles and all centered quadratics with lifts, including height 13.
    low=[]
    for a,b in [(0,1)]+[(a,0) for a in range(1,13)]:
        for c in range(13):
            n=[(a*x*x+b*x+c)%13 for x in range(13)]
            if sum(n)<=52<=sum(n)+13*n.count(0):
                assert sum(n)==52 and a and c==(4 if pow(a,6,13)==1 else 8)
                low.append((a,c))
    assert len(low)==12
    assert all((16+4*r-12)%13 for r in range(5))
    cubics=profiles_with_height(6,3,9)
    assert len(cubics)==8
    for c in cubics:
        n=[sum(a*x**i for i,a in enumerate(c))%13 for x in range(13)]
        assert (sum(v*v for v in n)-13*36)==26*3

def check_saved_census():
    total=Counter()
    for path in sorted((HERE/'census').glob('model-*.json')):
        data=json.loads(path.read_text())
        by=Counter()
        for record in data['affine_classes']:
            grid=bytes.fromhex(record['grid'])
            assert len(grid)==169 and sum(grid)==52
            counts=[[sum(grid[13*t+x if s==13 else 13*x+(s*x+t)%13] for x in range(13))
                     for t in range(13)] for s in range(14)]
            assert [s for s,row in enumerate(counts) if max(row)==4]==data['mask']
            assert max(map(max,counts))==record['height'] and max(grid)==record['fiber']
            by[record['height'],record['fiber']]+=record['translation_classes']
        assert sorted((h,a,n) for (h,a),n in by.items())==list(map(tuple,data['height_fiber_counts']))
        total.update(by)
    assert sum(total.values())==2800 and sum(n for (h,a),n in total.items() if a==1)==1264

def check_proof_files():
    directory=HERE/'certificates'
    count=0
    for manifest in directory.glob('*.json'):
        records=json.loads(manifest.read_text())
        if manifest.stem=='join':
            for key,cnf_hash,proof_hash,checked,second in records:
                assert checked=='s VERIFIED' and second=='CaDiCaL UNSAT'
                data=(directory/f'join-{key}.drat.xz').read_bytes()
                assert sha256(lzma.decompress(data)).hexdigest()==proof_hash
                count+=1
        else:
            with ZipFile(manifest.with_suffix('.zip')) as archive:
                assert len(archive.namelist())==len(records)
                for r in records:
                    if isinstance(r,dict):
                        key,proof_hash=r['mask'],r['proof']
                    else:
                        key,proof_hash=r[0],r[-3]
                        assert r[-2:]==['s VERIFIED','CaDiCaL UNSAT']
                    assert sha256(lzma.decompress(archive.read(str(key)))).hexdigest()==proof_hash
                    count+=1
    assert count==2464
    print('All 2,464 archived proof hashes match the verification manifests.')

def main():
    # New slice lemmas, second implementation independent of CNF.
    sys.path.insert(0,str(OLDER))
    from slices import search
    for params in [(9,11,5),(5,8,5),(4,6,6),(9,10,3),(10,12,3),(7,8,3),(7,9,4)]:
        assert search(*params) is None,params
    for m,expected in [(4,0),(6,546)]:
        eligible,records=classify(m)
        assert len(eligible)==expected
        print('abscissas',m,'orbits',len(records),'eligible literal sets',len(eligible))
    for mask,expected in zip(BAD_MASKS,[12,0,0,24]):
        count=0
        for grid in grids(mask):
            audit(grid,mask,eligible)
            count+=1
        assert count==expected
        print('special slopes',mask,'normalized grids',count)
    small_heights()
    for a in range(2,13):
        assert [h for h in permutations(range(4))
                if {((1-a)*i+a*y)%13 for i,y in enumerate(h)}==set(range(4))]==[tuple(range(4))]
    from instances52 import cases as lift_cases
    manifests={}
    for path in (HERE/'certificates').glob('lift-*.json'):
        assert path.with_suffix('.zip').is_file()
        for rec in json.loads(path.read_text()):
            key=path.stem[5:],rec['mask']
            assert key not in manifests and rec['check']=='s VERIFIED' and rec['second']=='CaDiCaL UNSAT'
            assert len(rec['cnf'])==len(rec['proof'])==64
            manifests[key]=rec['stats']
    assert {(name,mask) for name,mask,data in lift_cases()}==set(manifests)
    assert len(manifests)==329 and sum(a+b for a,b,_,_,_ in manifests.values())==1974458
    assert all(not open_count for _,_,_,open_count,_ in manifests.values())
    assert Counter(d for _,_,d,_,_ in manifests.values())=={0:228,1:91,2:10}
    check_saved_census()
    check_coupling()
    check_proof_files()
    print('All exact checks passed.')

if __name__=='__main__':
    main()
