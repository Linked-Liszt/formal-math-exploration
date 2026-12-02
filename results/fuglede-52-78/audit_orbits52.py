"""Recheck grid classes in GAP as orbits of degree-338 permutations.

Mark a point in the first copy of the plane if present, and in the second
copy if its multiplicity is two. Do not center or canonicalize translations.
"""
from pathlib import Path
import json
import shutil
import subprocess
from census52 import linear_maps

HERE=Path(__file__).resolve().parent
def main():
    gap=shutil.which('gap')
    if not gap:raise RuntimeError('place GAP on PATH')
    code=['p:=13;;','ok:=0;;']
    for path in sorted((HERE/'census').glob('model-*.json')):
        data=json.loads(path.read_text())
        base_maps=list(linear_maps(data['mask']))
        base_maps.extend([[(i+13)%169 for i in range(169)],
                          [13*(i//13)+(i+1)%13 for i in range(169)]])
        perms=[[x+1 for x in g]+[x+170 for x in g] for g in base_maps]
        code.extend([f'gens:=List({perms},PermList);;', 'g:=Group(gens);;',
                     f'if Size(g)<>{169*(len(perms)-2)} then Error("group");fi;',
                     'g:=Group(SmallGeneratingSet(g));;'])
        reps=[]
        counts=[]
        for record in data['affine_classes']:
            f=bytes.fromhex(record['grid'])
            reps.append([i+1 for i,a in enumerate(f) if a]+[i+170 for i,a in enumerate(f) if a==2])
            counts.append(record['translation_classes']*169)
        code.extend([f'reps:={reps};;',f'counts:={counts};;',
                     'for i in [1..Length(reps)] do',
                     '  o:=Orbit(g,reps[i],OnSets);;',
                     '  if Length(o)<>counts[i] or Intersection(reps,o)<>[reps[i]] then Error("class");fi;',
                     '  ok:=ok+1;;','od;'])
    code.extend(['Print("verified classes ",ok,"\\n");','QUIT;'])
    r=subprocess.run([gap,'-q','-T'],input='\n'.join(code)+'\n',text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
    target=sum(len(json.loads(p.read_text())['affine_classes'])
               for p in (HERE/'census').glob('model-*.json'))
    if f'verified classes {target}' not in r.stdout or 'Error,' in r.stdout:
        raise RuntimeError(r.stdout[-4000:])
    print(f'GAP independently verified {target} affine classes.')
if __name__=='__main__':main()
