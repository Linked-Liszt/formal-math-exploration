"""Direct incidence CNF for the final 78-point join."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse
import json
import lzma
import subprocess
from pysat.formula import CNF, IDPool
from coupling import SIX_MASKS, signatures, sequences, tag, intercept

HERE=Path(__file__).resolve().parent
SCRATCH=HERE.parents[1]/'.scratch'/HERE.name

def formula(rows,seq,minimum):
    ids=IDPool()
    f=CNF()
    def var(*key): return ids.id(key)
    axes=range(len(rows[0]))
    for t in range(13):
        f.append([var('row',t,r) for r in range(len(rows))])
    # A selected word must agree with every selected row. Labels on each
    # coordinate are one-hot; rows and words only need existential selection.
    for j in axes:
        labels=sorted({r[j] for r in rows})
        words=[q for q in seq if set(q)<=set(labels)]
        f.append([-var('axis',j)]+[var('word',j,h) for h in range(len(words))])
        for t in range(13):
            for a,b in combinations(labels,2):
                f.append([-var('value',t,j,a),-var('value',t,j,b)])
            for h,q in enumerate(words):
                f.append([-var('word',j,h),var('value',t,j,q[t])])
            for h,r in enumerate(rows):
                f.append([-var('row',t,h),var('value',t,j,r[j])])
    for subset in combinations(axes,len(axes)-minimum+1):
        f.append([var('axis',j) for j in subset])
    return f

def planted_join(cnf,mask,sites):
    """Thirteen parallel copies of a legal six-site slice. Test the local join."""
    from unittest.mock import patch
    import coupling
    import projections

    axes=sorted(set(range(14))-set(mask))
    projections_of_slice=[tuple(sorted(intercept(q,s) for q in sites)) for s in axes]
    assert all(len(set(r))==6 for r in projections_of_slice)
    rows=signatures(mask)
    planted=tuple(tag(r) for r in projections_of_slice)
    assert planted in rows
    # Each projected cylinder consists of six complete horizontal lines. Its
    # exceptional profile is zero modulo 13. Draw the actual integer profiles
    # from the production residue-lift catalogue, then run grid reconstruction,
    # affine word enumeration, signature filtering and the full six-axis join.
    # One exceptional direction is a single projective orbit. At mass 78,
    # its residue-zero catalogue consists of *all* six-line cylinders.
    # No row of the planted slice selects or removes a catalogue entry.
    catalogue=[(row,) for row in projections.profiles(0,0,0)]
    with patch.object(coupling,'BAD_MASKS',((),(0,))), \
         patch.object(projections,'profile_tuples',return_value=catalogue):
        words=sequences.__wrapped__()
    assert all((label,)*13 in words for label in planted)
    assert coupling.join(rows,words,6)
    formula(rows,words,6).to_file(cnf)
    for solver in ('kissat','cadical'):
        assert subprocess.run([solver,'-q',cnf],capture_output=True).returncode==10


def controls(cnf):
    # Known spectral plane {(x,0,t)} with spectrum {(u,0,v)}. Its slices
    # are full lines. All transverse projections are bijections in every row.
    B=[(x,0,t) for x in range(13) for t in range(13)]
    assert all(len({(a*x+b*t)%13 for x,_,t in B})==13 for a in range(13) for b in range(13) if a or b)
    labels=tuple(tag(tuple(sorted(intercept((x,0),s) for x in range(13)))) for s in range(1,9))
    q=(labels[0],)*13
    formula([labels],[q],6).to_file(cnf)
    for solver in ['kissat','cadical']:
        assert subprocess.run([solver,'-q',cnf],capture_output=True).returncode==10
    planted_join(cnf,SIX_MASKS[1],((0,0),(1,0),(0,9),(0,10),(0,11),(12,9)))

def main(create):
    cnf=SCRATCH/'join.cnf'
    proof=SCRATCH/'join.drat'
    directory=HERE/'certificates'
    SCRATCH.mkdir(exist_ok=True,parents=True)
    controls(cnf)
    records=[]
    for mask in SIX_MASKS:
        key=sum(1<<s for s in mask)
        compressed=directory/f'join-{key}.drat.xz'
        formula(signatures(mask),sequences(),6).to_file(cnf)
        if create:
            assert subprocess.run(['kissat','-q',cnf,proof],capture_output=True).returncode==20
            compressed.write_bytes(lzma.compress(proof.read_bytes()))
        else: proof.write_bytes(lzma.decompress(compressed.read_bytes()))
        out=subprocess.run(['drat-trim',cnf,proof],capture_output=True,check=True)
        assert b's VERIFIED' in out.stdout.splitlines()
        assert subprocess.run(['cadical','-q',cnf],capture_output=True).returncode==20
        records.append([key,sha256(cnf.read_bytes()).hexdigest(),sha256(proof.read_bytes()).hexdigest(),
                        's VERIFIED','CaDiCaL UNSAT'])
    manifest=directory/'join.json'
    if create:manifest.write_text(json.dumps(records,indent=1)+'\n')
    else:assert records==json.loads(manifest.read_text())
    print('Five final coupling proofs verified.')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--create',action='store_true')
    main(parser.parse_args().create)
