"""Run with networkx and sympy. Uses the Graph Atlas only for connected components."""
import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from math import comb, factorial

import networkx as nx
from sympy import Matrix, symbols, diag

root = Path(__file__).resolve().parents[1]
atlas = [g for g in nx.graph_atlas_g() if len(g) and nx.is_connected(g)
         and g.number_of_edges() <= 6]


def component_lists(n, budget, start=0):
    if not n:
        yield []
    else:
        for i in range(start, len(atlas)):
            g = atlas[i]
            if len(g) <= n and g.number_of_edges() <= budget:
                for rest in component_lists(n-len(g), budget-g.number_of_edges(), i):
                    yield [g, *rest]


def check_box(h, data):
    # Work in integer numerator coordinates. Residual has denominator scale^2,
    # Jacobian has denominator scale. Differentiate products by their two factors.
    scale, radius_inv = 10**14, 10**7
    rows, free = data
    n, r = len(rows), len(rows[0])
    assert n == len(h) and 0 < r < n and all(len(t) == r for t in rows)
    equations = []
    for a, b in combinations_with_replacement(range(r), 2):
        equations.append(([(i*r+a, i*r+b) for i in range(n)], scale**2*(a == b)))
    for a, b in sorted(h.edges):
        equations.append(([(a*r+i, b*r+i) for i in range(r)], 0))
    assert len(set(free)) == len(free) == len(equations)
    assert all(0 <= j < n*r for j in free)
    point = sum(rows, [])
    jac, residual = [], []
    for pairs, target in equations:
        gradient = [0]*len(point)
        for a, b in pairs:
            gradient[a] += point[b]
            gradient[b] += point[a]
        jac.append([gradient[j] for j in free])
        residual.append(sum(point[a]*point[b] for a,b in pairs)-target)
    inv = Matrix(jac).inv()
    assert max(map(abs, inv*Matrix(residual))) * 2*radius_inv < scale
    assert max(sum(map(abs, row)) for row in inv.tolist()) * 4*n*scale < radius_inv
    for i,j in nx.non_edges(h):
        dot = sum(a*b for a,b in zip(rows[i], rows[j]))
        assert abs(dot)*radius_inv**2 > r*scale*(2*max(map(abs,point))*radius_inv+scale)


def census():
    records = json.loads((root/'projectors.json').read_text())
    certified = []
    for key, data in records.items():
        order, edges = key.split(':')
        h = nx.empty_graph(int(order))
        h.add_edges_from(tuple(map(int, edge)) for edge in edges.split(','))
        check_box(h, data)
        certified.append(h)
    for n in range(3,9):
        counts = [0]*4  # bipartite ordinary, double-star, triangle exception, box
        labeled = [0]*(n-1)
        for parts in component_lists(n, n-2):
            h = nx.disjoint_union_all(parts)
            automorphisms = sum(1 for _ in nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
            labeled[h.number_of_edges()] += factorial(n)//automorphisms
            if nx.is_bipartite(h):
                double = (len(parts)==2 and min(map(len,parts))==1
                          and nx.is_tree(max(parts,key=len))
                          and nx.diameter(max(parts,key=len))<=3)
                counts[int(double)] += 1
            elif n==5 and sorted(map(len,parts))==[1,1,3]:
                counts[2] += 1
            else:
                matches = [i for i,g in enumerate(certified) if nx.is_isomorphic(h,g)]
                assert len(matches)==1
                certified.pop(matches[0])
                counts[3] += 1
        assert labeled == [comb(comb(n,2),k) for k in range(n-1)]
        print(n, counts, sum(labeled))
    assert not certified
    # Destructive test on a private copy of a rational center.
    key, data = next(iter(records.items()))
    h = nx.empty_graph(int(key.split(':')[0]))
    h.add_edges_from(tuple(map(int, edge)) for edge in key.split(':')[1].split(','))
    data[0][0][0] += 10**14
    try:
        check_box(h,data)
    except AssertionError:
        return
    raise AssertionError('bad center accepted')


def spectra():
    word = '01001001'
    a = diag(-1,-1,0,0,0,2,2,5)
    for i,j in combinations(range(8),2):
        if word[j]=='1':
            a[i,j]=a[j,i]=2 if (i,j)==(4,7) else 1
    x = symbols('x')
    assert a.charpoly(x).as_expr().expand()==((x+2)**2*x**3*(x-2)**2*(x-7)).expand()
    b = diag(2,2,2,0,0)
    for i,j in combinations(range(5),2):
        if j>=3:
            b[i,j]=b[j,i]=1
    assert b.charpoly(x).as_expr().expand()==((x+1)**2*(x-2)**2*(x-4)).expand()


if __name__ == '__main__':
    spectra()
    census()
