"""Independent plane evaluations, pencil arrangements, and angular spectra."""
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
from random import Random
import sys

import numpy as np
from sympy import Matrix
from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from schedules import AXES, W  # Witness inputs only.


def cross(a, b):
    return tuple(a[(j+1)%3]*b[(j+2)%3] - a[(j+2)%3]*b[(j+1)%3] for j in range(3))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def key(a):
    divisor = gcd(*a) * next((1 if i > 0 else -1 for i in a if i), 1)
    return tuple(i//divisor for i in a)


def restriction(L, normals):
    rows = []
    powers = [(r, s, L-r-s) for r in range(L+1) for s in range(L-r+1)]
    for n in normals:
        u = cross(n, (0, 0, 1) if any(n[:2]) else (1, 0, 0))
        v = cross(n, u)
        for h in range(L+1):
            x, y, z = (a+h*b for a, b in zip(u, v))
            rows.append([x**i * y**j * z**k for i, j, k in powers])
    return Matrix(rows).to_DM().rank() if rows else 0


def planes():
    rng = Random(7723)
    for L in (2, 4, 6):
        for pencil in (False, True):
            normals = []
            while len(normals) < L+2:
                n = tuple(rng.randrange(-7, 8) for _ in range(3))
                if pencil:
                    n = cross(n, (3, 5, -7))
                if any(n) and key(n) not in normals:
                    normals.append(key(n))
            for m in range(L+3):
                test = normals[:m] + [tuple(-3*t for t in a) for a in normals[:m:2]]
                assert restriction(L, test) == comb(L+2, 2) - (comb(L-m+2, 2) if m <= L else 0)


def ordinary(axes):
    axes = set(map(key, axes))
    secants = {key(cross(a,b)) for a,b in combinations(axes,2)}
    # All generic secant points in this calculation have loss one.
    assert all(sum(dot(s,a)==0 for a in axes)==2 for s in secants)
    vertices = {key(cross(a,b)) for a,b in combinations(secants,2)} - axes
    return min([len(axes)-1] + [len({key(cross(a,k)) for a in axes}) for k in vertices])


def oblique(axes):
    # Certified interval intersections via elimination in one Cartesian coordinate.
    ctx.prec = 100
    points = []
    for i,j in combinations(range(len(axes)),2):
        a,b = axes[i],axes[j]
        A,B = dot(a,a),dot(b,b)
        c = abs(dot(a,b))
        # cos(separation) < cos(sum of cap radii).
        assert c+1 < arb((A-1)*(B-1)).sqrt()
        u = max(range(3),key=lambda h:abs(cross(a,b)[h]))
        v,w = (u+1)%3,(u+2)%3
        det = a[v]*b[w]-a[w]*b[v]
        for sign in (-1,1):
            intercept = [0]*3
            slope = [1]*3
            intercept[v] = arb(b[w]-sign*a[w])/det
            intercept[w] = arb(sign*a[v]-b[v])/det
            slope[v] = arb(a[w]*b[u]-a[u]*b[w])/det
            slope[w] = arb(a[u]*b[v]-a[v]*b[u])/det
            U,V,F = dot(slope,slope),dot(intercept,slope),dot(intercept,intercept)-1
            discriminant = V**2-U*F
            assert discriminant > 0
            for side in (-1,1):
                t = (-V+side*discriminant.sqrt())/U
                pt = tuple(h+t*s for h,s in zip(intercept,slope))
                assert all(abs(dot(pt,e))>1 for k,e in enumerate(axes) if k not in (i,j))
                points.append(pt)
    for a,b in combinations(range(len(points)),2):
        normal = cross(points[a],points[b])
        assert all(abs(dot(normal,t))>0 for t in points[b+1:])
    return len(points)


def two_mount(k):
    k = np.array(k,dtype=float)
    k /= np.linalg.norm(k)
    u = np.cross(k, [0,0,1])
    u /= np.linalg.norm(u)
    v = np.cross(k,u)
    angles = []
    for j in (0,1):
        h = np.hypot(u[j],v[j])
        center = np.arctan2(v[j],u[j]) + np.pi/2
        for i in range(-4,5):
            if abs(i)/10 <= h:
                t = center + np.arcsin(i/(10*h))
                if all(abs(np.sin(t-old))>1e-12 for old in angles):
                    angles.append(t)
    # Real orthonormal trig basis on the longitude circle.
    th = 2*np.array(angles)
    rows = [np.ones_like(th)]
    for j in range(1,5):
        rows.extend([np.sqrt(2)*np.cos(j*th),np.sqrt(2)*np.sin(j*th)])
    return len(th),np.linalg.cond(np.array(rows).T)


def orthogonal_bound():
    # Real Fourier basis (1,cos(2 phi),sin(2 phi)); domain metric diag(1,1/2,1/2).
    # Order coordinates by magnitude: 0 <= x <= y <= 1, z=1.
    stack = [(0,0,0)]
    leaves = depth = 0
    while stack:
        i,j,d = stack.pop()
        if i>j:  # adjacent discarded cells have their diagonal corner covered
            continue
        def cell(i):
            return arb((2*i+1)*2.0**(-d-1),2.0**(-d-1))
        x,y = cell(i),cell(j)
        den = (1+y**2).sqrt()
        norm = (1+x**2+y**2).sqrt()
        # first basis vector in the yz plane, second from cross product
        p = (0,1/den,-y/den)
        q = (-den/norm,x*y/(den*norm),x/(den*norm))
        g00 = -arb(9)/16
        g11 = g22 = g00/2
        g01 = g02 = g12 = arb(0)
        for a,b in zip(p,q):
            H = a**2+b**2
            if not H>arb(1)/4:
                continue
            X,Y = (a**2-b**2)/H,2*a*b/H
            C = 1/(2*H)-1
            S2 = 1-C**2
            g00 += 2
            g01 += 2*C*X
            g02 += 2*C*Y
            g11 += 2*(C**2*X**2+S2*Y**2)
            g22 += 2*(C**2*Y**2+S2*X**2)
            g12 += 2*(C**2-S2)*X*Y
        # Positive first pivot and positive-definite 2x2 Schur complement.
        if g00>0:
            A,B,D = g11-g01**2/g00,g12-g01*g02/g00,g22-g02**2/g00
            if A>0 and D>0 and A*D>B**2:
                leaves += 1
                depth = max(depth,d)
                continue
        assert d<17
        stack.extend((2*i+a,2*j+b,d+1) for a,b in product(range(2),repeat=2))
    return leaves,depth


if __name__ == '__main__':
    planes()
    minima = [ordinary(AXES[:L+3]) for L in range(2,13,2)]
    assert minima == list(range(3,14,2))
    print("ordinary prefix minima", minima)
    try:
        oblique([W[0],W[1],W[0]])
    except AssertionError:
        pass
    else:
        raise AssertionError("duplicate trajectory accepted")
    print("oblique common rays", oblique(W))
    print("real-basis certificate (leaves, depth)", orthogonal_bound())
    for k in [(1,2,3),(100,1,0)]:
        print(k,two_mount(k))
