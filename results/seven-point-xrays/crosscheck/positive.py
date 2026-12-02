"""Turn an independent residual case positive and check the decoded SAT model."""
import json
import subprocess
import sys
from pathlib import Path
from residual import generate
from witness import ROOT,avoided,equal,fill


def main(d):
    w=json.loads((ROOT/'box4.json').read_text())['3/2/avoid']
    a,b,ps=([tuple(p) for p in w[k]] for k in ('A','B','sources'))
    v=tuple(sorted(set(a)^set(b)))
    path=d/'positive.cnf'
    generate(4,{v:tuple(ps)},path,lambda n,p:'avoid')
    result=subprocess.run(['kissat',str(path)],capture_output=True,text=True)
    assert result.returncode==10
    true={int(x) for row in result.stdout.splitlines() if row.startswith('v ') for x in row[2:].split()}
    # Read the first grid's raw occupancy bits, then recover its companion by XOR.
    a={divmod(i,4) for i in range(16) if i+1 in true}
    b=a^set(v)
    assert fill(a)==a and fill(b)==b and equal(a,b,ps,False)
    assert avoided(ps,list(a|b))
    print('positive independent CNF: explicit hull-avoiding 4-grid pair passed')


if __name__=='__main__':main(Path(sys.argv[1]))
