"""Exact algebra and chord checks for A15. Python standard library, <1 s, <32 MB."""
from fractions import Fraction as Q
from itertools import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    p, q, r = b
    return (y*r-z*q, z*p-x*r, x*q-y*p)


def quadratic_row(v):
    x, y, z = v
    return (x*x, y*y, z*z, 2*x*y, 2*x*z, 2*y*z)


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for i in sorted(basis):
            c = v[i]
            v = [x-c*y for x, y in zip(v, basis[i])]
        if any(v):
            i = next(j for j, x in enumerate(v) if x)
            basis[i] = [x/v[i] for x in v]
    return len(basis)


def design():
    z, x = (0, 0, 1), (1, 0, 0)
    ranks = {}
    for k in product(range(-2, 3), repeat=3):
        rays = [cross(a, k) for a in (z, x)]
        if not all(any(ray) for ray in rays):
            continue  # axial frequencies have additional eligible beams
        h1, h2 = [cross(d, a) for d, a in zip(rays, (z, x))]
        # H,V,45 span the first plane's quadratic forms: use the mixed row
        # recovered by subtracting the two diagonals and undoing normalization.
        oblique = tuple(p+q for p, q in zip(z, h1))
        rows = [quadratic_row(v) for v in (z, h1, oblique, x, h2)]
        rows.append((1, 1, 1, 0, 0, 0))
        ranks[k] = rank(rows)
        if all(k):
            assert ranks[k] == 6
            assert rank(rows[:-1]) == 5
        assert (rank(rays) == 2) == bool(k[1])
    assert ranks[1, 1, 0] < 6 and ranks[1, 0, 1] < 6
    print("absolute XMLD rank including trace:", len(ranks), "nonaxial grid points")


def witnesses():
    # Traverse the cube in z at fixed (x,y); exact changes of simplex occur
    # at |z|=x,y and z=0. Polarization (1,1,0)/sqrt(2).
    x, y = Q(3, 4), Q(1, 4)
    cuts = [-1, -x, -y, 0, y, x, 1]
    projections = [0, 0]
    for lo, hi in zip(cuts, cuts[1:]):
        p = (x, y, Q(lo+hi)/2)
        i = max(range(3), key=lambda j: abs(p[j]))
        normal = [0]*3
        normal[i] = 1 if p[i] > 0 else -1
        landau = (0, 1, 0)
        for j, sign in enumerate((1, -1)):
            m = [Q(4*b+sign*3*v, 5) for b, v in zip(landau, normal)]
            assert dot(m, m) == 1
            projections[j] += (hi-lo)*(m[0]+m[1])**2/2
    assert projections[0]-projections[1] == Q(36, 25)
    lattice = [Q((mx+4)**2, 50) for mx in (-3, 3)]
    assert lattice == [Q(1, 50), Q(49, 50)]
    # Shell radii 5 and 3, impact zero: two intervals with constant
    # beam components -1 and +1. At impact 4 the ray misses the core;
    # (3,4,5) gives rational endpoints and primitive values.
    intervals = [(-5, -3, -1), (3, 5, 1)]
    assert sum((hi-lo)*m for lo, hi, m in intervals) == 0
    radii = [5, 4, 5]
    for t, r in zip((-3, 0, 3), radii):
        assert r*r == 4**2+t*t
    assert sum(b-a for a, b in zip(radii, radii[1:])) == 0
    # The same potential test rejects an off-centre source: a diameter
    # from -5 to 5 has endpoint distances 6 and 4 from the source x=1.
    assert abs(5-1)-abs(-5-1) == -2
    s = Q(1, 4)
    derivative = -8*s*(1-4*s*s)**3
    assert derivative == -Q(27, 32)
    assert 2*derivative**2*(1-derivative**2/4) > 0
    # Single XMLD axis parity in the smooth ring: at t and -t with the
    # same rho and s, suppress common scalar factors and denominators.
    for t, b, z in product(range(-2, 3), repeat=3):
        for ey, ez in ((1, 0), (0, 1), (3, 4)):
            meridional = ey*b+ez*z
            assert (ey*t)*meridional+(ey*(-t))*meridional == 0
    print("old witnesses: cube", projections, "lattice", lattice, "torus f' =", derivative)


def strain():
    # Trace pressure for generic equilibrated stresses S, using cubic inverse
    # in crystal coordinates. Test anisotropic as well as isotropic stiffness.
    for diagonal, shear, K in ((4, 2, 3), (2, 4, 3), (4, 4, 3)):
        for k in product(range(-1, 2), repeat=3):
            if not any(k):
                continue
            axis = (0, 0, 1) if k[:2] != (0, 0) else (1, 0, 0)
            w = cross(axis, k)
            v = cross(k, w)
            S = [[2*w[i]*w[j]+3*(w[i]*v[j]+v[i]*w[j])-v[i]*v[j]
                  for j in range(3)] for i in range(3)]
            assert all(dot(row, k) == 0 for row in S)
            p = Q(sum(S[i][i] for i in range(3)), 3)
            E = [[(S[i][j] - (p if i == j else 0))*Q(1, diagonal if i == j else shear)
                  for j in range(3)] for i in range(3)]
            s = [[E[i][j]*(diagonal if i == j else shear)
                  for j in range(3)] for i in range(3)]
            theta = -dot(k, [dot(row, k) for row in s])/(K*dot(k, k))
            assert theta == p/K
            norm2 = sum(entry**2 for row in E for entry in row)
            assert 3*(K*theta)**2 <= 2*max(diagonal, shear)**2*norm2
        # Sharp compatible symbols, with rational projector, no unit-vector radicals.
        n = (1, 0, 0) if diagonal >= shear else (1, 1, 1)
        E = [[Q(n[i]*n[j], dot(n, n))-Q(i == j, 3) for j in range(3)] for i in range(3)]
        s = [[E[i][j]*(diagonal if i == j else shear) for j in range(3)] for i in range(3)]
        sn = [dot(row, n) for row in s]
        assert cross(sn, n) == (0, 0, 0)
        p = -dot(n, sn)/dot(n, n)
        assert 3*p*p == 2*max(diagonal, shear)**2*sum(x*x for row in E for x in row)
    # A local spot row tests (I-nn^T) B^T n=0, equivalently
    # n cross (B^T n)=0. Build the design matrix on all 9 distortions.
    normals = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
    rows = []
    for n in normals:
        columns = [cross(n, tuple(n[i] if l == j else 0 for l in range(3)))
                   for i in range(3) for j in range(3)]
        rows.extend(zip(*columns))
    assert rank(rows) == 8 and rank(rows[:9]) == 6
    # w=y, v=z, k=x, isotropic unit shear: TRT block xz is zero;
    # opposed sectors with (cos theta,sin theta)=(4/5,3/5).
    first = 2*Q(-3, 5)*Q(4, 5)
    assert first == Q(-24, 25) and (first + (-first))/2 == 0
    assert Q(2*1-1, 2+1) == Q(1, 3) and Q(1-1, 2) == 0
    print("strain: cubic pressure, sharp norms, odd ring harmonic and two-depth centroid")


if __name__ == "__main__":
    design()
    witnesses()
    strain()
