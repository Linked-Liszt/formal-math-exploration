"""Adversarial API calls and count of the submitted prime-table labels."""
import csv
from collections import Counter
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'reference'))
from recovery import analyze, YES, GEN, NO


def main():
    for ns,mask,weights,field,expect in [
        ([1], [], [], 'real',(0,YES,YES)),
        ([1],[(0,)],[2],'complex',(1,YES,YES)),
        ([2,2,2],[(0,0,0),(0,0,1),(0,1,0),(1,0,0)],None,'complex',(7,NO,GEN)),
        ([2,2,2],[(0,0,0),(0,0,1),(0,1,0),(1,0,0)],None,'real',(7,YES,GEN)),
    ]:
        v=analyze(ns,mask,weights,field)
        assert (v['D'],v['known'],v['support'])==expect
    for ns,mask in [([2,2],[(0,1),(0,1)]),([2],[(0,),(1,),(2,)]),
                    ([2],[(0,),(1,),(0,)]),([],[])]:
        try:
            analyze(ns,mask)
        except ValueError as e:
            print(ns,mask,e)
        else:
            raise AssertionError(mask)
    mask=[(0,0),(0,1),(0,2),(0,3),(1,0)]
    for factors,sites in [([2,4],mask),([4,2],[(b,a) for a,b in mask])]:
        print('factor order',factors,analyze(factors,sites))
    counts=Counter()
    for r in csv.DictReader((ROOT/'prime.csv').open()):
        if int(r['D'])>len(r['sites'].split()):
            counts[(r['p'],r['d'],r['real_known'],r['complex_known'])]+=1
    print(counts)


if __name__=='__main__':
    main()
