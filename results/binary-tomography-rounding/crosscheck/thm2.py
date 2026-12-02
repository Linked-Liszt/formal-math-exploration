"""Check the hypotheses of Theorem 2 (as printed, Dulio-Pagani 2019, Section 3) for an ordered S=(u1,u2,u3,u4)."""


def theorem2(M, N, S):
    u1, u2, u3, u4 = S
    add = lambda p, q: (p[0] + q[0], p[1] + q[1])
    sub = lambda p, q: (p[0] - q[0], p[1] - q[1])
    neg = lambda p: (-p[0], -p[1])
    if u4 == sub(add(u1, u2), u3):
        rel = "u4=u1+u2-u3"
    elif u4 == add(add(u1, u2), u3):
        rel = "u4=u1+u2+u3"
    else:
        return {"ok": False, "why": "u4 != u1+u2+-u3"}
    h = sum(a for a, b in S)
    k = sum(abs(b) for a, b in S)
    valid = h < M and k < N
    Shat = [sub(u1, u4), sub(u2, u4), add(u1, u2)]
    D = set()
    for v in list(S) + Shat:
        D.add(v)
        D.add(neg(v))
    mh, nk = M - h, N - k
    A, B = set(), set()
    for (a, b) in D:
        if abs(a) > abs(b):
            A.add((a, b))
        elif abs(b) > abs(a):
            B.add((a, b))
        else:
            (A if min(mh, nk) == mh else B).add((a, b))
    c5 = (not A) or min(abs(a) for a, b in A) >= min(mh, nk)
    c6 = (not B) or min(abs(b) for a, b in B) >= min(mh, nk)
    c7 = (not (mh < nk)) or all(abs(a) >= mh or abs(b) >= nk for a, b in B)
    c8 = (not (nk < mh)) or all(abs(a) >= mh or abs(b) >= nk for a, b in A)
    return {"rel": rel, "h": h, "k": k, "M-h": mh, "N-k": nk, "valid": valid,
            "Shat": Shat, "A": sorted(A), "B": sorted(B),
            "(5)": c5, "(6)": c6, "(7)": c7, "(8)": c8,
            "ok": valid and c5 and c6 and c7 and c8}
