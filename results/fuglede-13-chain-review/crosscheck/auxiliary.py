"""Recover the 15 supplementary marked charts at height 8; checksum report."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import numpy as np
F=range(13)
D=Path(__file__).resolve().parents[2]/'fuglede-52-78'
X,Y=np.indices((13,13))
def main():
    rows=[]
    for file in (D/'census').glob('*.json'):
        doc=json.loads(file.read_text())
        good=set(doc['mask'])
        for r in doc['affine_classes']:
            if r['height']!=8:continue
            G=np.frombuffer(bytes.fromhex(r['grid']),dtype=np.uint8).reshape(13,13)
            images=[]
            for a,b,c,d in product(F,repeat=4):
                if (a*d-b*c)%13==0:continue
                dxdy=[(b,d) if s==13 else (a+b*s,c+d*s) for s in good]
                if any((y*pow(x,-1,13)%13 if x%13 else 13) not in good for x,y in dxdy):continue
                A=G[(a*X+b*Y)%13,(c*X+d*Y)%13]
                images.append(min(np.roll(A,(u,v),(0,1)).tobytes() for u,v in product(F,repeat=2)))
            Q=np.argwhere(np.frombuffer(min(images),dtype=np.uint8).reshape(13,13))
            for s in range(14):
                x,y=Q.T
                u,t=(y,x) if s==13 else (x,(y-s*x)%13)
                if max(np.bincount(t))!=8:continue
                rows.append(tuple(v for v in F if max(np.bincount((u+v*t)%13))==4))
    R=sorted(set(rows))
    assert len(rows)==15 and len(R)==10
    for i in range(15):
        entries=json.loads((D/'certificates'/f'height8-{i}.json').read_text())
        assert [tuple(r[1]) for r in entries]==R
    print('height-eight charts',len(rows),'masks',len(R),'actual entries',len(rows)*len(R))
if __name__=='__main__':main()
