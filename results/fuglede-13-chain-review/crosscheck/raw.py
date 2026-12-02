"""Independent full-group CP-SAT model. One worker, no projection tables.
The deadline is for a sensitivity experiment; small.py supplies exact decisions."""
from ortools.sat.python import cp_model
from itertools import product,combinations
from pathlib import Path
import os
def run(p,m):
    grid=list(product(range(p),repeat=3))
    def direction(v):
        c=pow(next(x for x in v if x),-1,p)
        return tuple(t*c%p for t in v)
    ns=sorted({direction(v) for v in grid[1:]})
    model=cp_model.CpModel()
    E=[model.new_bool_var(f'e{i}') for i in range(len(grid))]
    B=[model.new_bool_var(f'b{i}') for i in range(len(grid))]
    for X in (E,B):
        model.add(sum(X)==m*p)
        model.add(X[0]==1)
    # An intermediate spectrum and support both span affinely; normalize only E.
    for u in [(1,0,0),(0,1,0),(0,0,1)]:
        model.add(E[grid.index(u)]==1)
    # One-direction test suffices since cardinalities agree.
    active={v:model.new_bool_var(str(v)) for v in ns}
    for i,j in combinations(range(len(B)),2):
        v=direction(tuple((a-b)%p for a,b in zip(grid[i],grid[j])))
        model.add_bool_or([~B[i],~B[j],active[v]])
    for v in ns:
        parts=[[] for _ in range(p)]
        lines={}
        pivot=next(i for i,t in enumerate(v) if t)
        for j,u in enumerate(grid):
            parts[sum(a*b for a,b in zip(u,v))%p].append(E[j])
            key=tuple((a-u[pivot]*b)%p for a,b in zip(u,v))
            lines.setdefault(key,[]).append(j)
        for row in parts:
            model.add(sum(row)<=m).only_enforce_if(active[v])
        for line in lines.values():
            model.add(sum(E[j] for j in line)<=min(m,p-m))
    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.max_time_in_seconds=6
    status=solver.solve(model)
    print(p,m,solver.status_name(status),flush=True)
    assert status in (cp_model.INFEASIBLE,cp_model.UNKNOWN)
    Path(os.environ['TMPDIR'],f'raw-{p}-{m}.txt').write_text(solver.response_stats())
if __name__=='__main__':
    for p in (3,5,7):
        for m in range(2,p):run(p,m)
