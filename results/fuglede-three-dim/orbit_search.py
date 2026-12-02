"""Find local positive controls using only one variable per rotation orbit.

Reproduce the search family with the tools Python. Solver choices of witnesses
can vary. verify.py checks the retained examples without a solver.
"""
from collections import defaultdict
from itertools import product
from ortools.sat.python import cp_model
import argparse


def search(n, boolean=False):
    p = 31
    g = next(a for a in range(2,p) if pow(a,n,p)==1 and
             all(pow(a,j,p)!=1 for j in range(1,n)))
    rotation = g if n==5 or boolean else g*g % p
    order = n if boolean else (5 if n==5 else 3)
    group = [pow(rotation,i,p) for i in range(order)]
    good = {-pow(g,i,p) % p for i in range(n)}
    orbits = {tuple(sorted({(t*x % p, y if boolean else pow(t,-1,p)*y % p) for t in group}))
              for x,y in product(range(p),repeat=2)}
    model = cp_model.CpModel()
    variables = {o: (model.new_bool_var(str(o[0])) if boolean or len(o)>1 else 2)
                 for o in sorted(orbits)}
    if boolean:
        model.add(variables[((0,0),)]==1)
        model.add(variables[((0,1),)]==1)
    for s in range(p+1):
        if s != p and min((s*t if boolean else s*t*t) % p for t in group) != s:
            continue
        lines = defaultdict(list)
        for orbit, v in variables.items():
            for x,y in orbit:
                lines[x if s==p else (y-s*x) % p].append(v)
        for line in lines.values():
            if s in good:
                model.add(sum(line)==2)
            else:
                model.add(sum(line)<=n)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.max_time_in_seconds = 120
    status = solver.solve(model)
    print(solver.status_name(status))
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        print([o[0] for o,v in variables.items() if (boolean or len(o)>1) and solver.value(v)])


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int,choices=(5,6))
    ap.add_argument("--boolean",action="store_true")
    args=ap.parse_args()
    search(args.n,args.boolean)
