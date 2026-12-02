"""An exact optimal scan about a single rotation axis (slope pairs (a,0)).
Side lengths are positive exact integers.
"""

if __package__:
    from .scalars import integer
else:
    from scalars import integer


def axis_scan(n):
    """Return (denominator, numerators) with strictly interior, rational slopes."""
    n = integer(n, "side")
    if n < 1:
        raise ValueError('positive size required')
    if n==1:
        return 1,[0]
    m=(n+2)//2
    # Adjacent magnitudes have disjoint score ranges; their signs alternate.
    powers=[(-n)**i for i in range(m)]
    bound=2*n*n*(n-1)*(n//2)*abs(powers[-1])
    denominator=1 << (2*bound).bit_length()
    return denominator,powers


def leading_blocks(n):
    """The bins in the nonzero leading coefficient of the determinant proof."""
    n = integer(n, "side")
    _, slopes=axis_scan(n)
    positive=range(1,n)
    bins=[(0,0)]
    for a in slopes:
        for j in positive:
            bins.extend([(a*j,j),(-a*j,-j)])
    ordered=sorted(bins)[:n*n]
    return [[j for _,j in ordered[k:k+n]] for k in range(0,n*n,n)]
