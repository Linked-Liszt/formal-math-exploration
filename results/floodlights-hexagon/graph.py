"""Exact budgeted row/column block covers and exhaustive observer-mask trees."""


def possible(rows, a, b):
    """Exact bipartite cover decision, branch on maximum-degree row."""
    if a < 0 or b < 0:
        return False
    small = [m for m in rows if m and m.bit_count() <= b]
    a -= sum(m.bit_count() > b for m in rows)
    if a < 0:
        return False
    if len(small) <= a:
        return True
    union = 0
    for m in small:
        union |= m
    if union.bit_count() <= b:
        return True
    # A column with more than a remaining neighbors is compulsory.
    frequent = 0
    counts = {}
    for mask in small:
        while mask:
            bit = mask & -mask
            counts[bit] = counts.get(bit, 0) + 1
            if counts[bit] == a + 1:
                frequent |= bit
            mask -= bit
    if frequent:
        return possible([m & ~frequent for m in small], a, b - frequent.bit_count())
    row = max(small, key=int.bit_count)
    if a == 0:
        return False
    count = small.count(row)
    small = [m for m in small if m != row]
    return possible(small, a - count, b) or possible(
        [m & ~row for m in small], a, b - row.bit_count()
    )


def exclude(options, full, nr, nc, rows_allowed, cols_allowed, subdiv=1):
    colmask = (1 << nc) - 1
    import os

    if os.environ.get("FLOOD_GRAPH") and max(nr, nc, rows_allowed, cols_allowed) <= 256:
        import struct, subprocess

        width = (nc + 7) // 8

        def encode(m):
            return b"".join(
                ((m >> (i * nc)) & colmask).to_bytes(width, "little") for i in range(nr)
            )

        data = bytearray(struct.pack("<5I", nr, nc, rows_allowed, cols_allowed, subdiv))
        data.extend(encode(full))
        for masks in options:
            data.extend(struct.pack("<I", len(masks)))
            for m in masks:
                data.extend(encode(m))
        answer = subprocess.check_output(
            [os.environ["FLOOD_GRAPH"]], input=data
        ).strip()
        assert answer in (b"excluded", b"survives")
        return answer == b"excluded"

    def tree(masks):
        if len(masks) == 1:
            return masks[0], ()
        h = len(masks) // 2
        l, r = tree(masks[:h]), tree(masks[h:])
        return l[0] | r[0], (l, r)

    trees = [tree(m) for m in options]
    # Different sides of the base give disconnected blocks. Partition rows
    # by the transitive closure of intersection of their original neighbors.
    groups = []
    for i in range(nr):
        mask = (full >> (i * nc)) & colmask
        merged = [i]
        keep = []
        for rows, cols in groups:
            if cols & mask:
                merged += rows
                mask |= cols
            else:
                keep.append((rows, cols))
        groups = keep + [(merged, mask)]

    def feasible(rows):
        if len(groups) != 2:
            return possible(rows, rows_allowed, cols_allowed)
        blocks = [[rows[i] for i in part] for part, _ in groups]
        degrees = [sorted([m.bit_count() for m in block]) for block in blocks]
        from bisect import bisect_right

        for b in range(cols_allowed + 1):
            bounds = [
                len(d) - bisect_right(d, k)
                for d, k in zip(degrees, (b, cols_allowed - b))
            ]
            for a in range(bounds[0], rows_allowed - bounds[1] + 1):
                if possible(blocks[0], a, b) and possible(
                    blocks[1], rows_allowed - a, cols_allowed - b
                ):
                    return True
        return False

    def intervals(rows):
        from functools import lru_cache

        q = subdiv

        @lru_cache(None)
        def cost(mask):
            k = 0
            while mask:
                low = mask & -mask
                mask &= ~((low << q) - 1)
                k += 1
            return k

        @lru_cache(None)
        def choose(i, a, cols):
            while i < len(rows) and not rows[i] & ~cols:
                i += 1
            if i >= len(rows):
                return True
            forced = 0
            for j in range(i, len(rows)):
                if cost(cols | rows[j]) > cols_allowed:
                    forced |= 1 << j
            if cost(forced) > a:
                return False
            if a and choose(i + q, a - 1, cols):
                return True
            c = cols | rows[i]
            return cost(c) <= cols_allowed and choose(i + 1, a, c)

        return choose(0, rows_allowed, 0)

    def divided_intervals(rows):
        from functools import lru_cache

        q = subdiv
        rowsides = [sorted(indices) for indices, cols in groups if cols]
        rowsides.sort()
        if len(rowsides) != 2:
            return intervals(rows)
        colsets = [0, 0]
        for t, indices in enumerate(rowsides):
            for i in indices:
                colsets[t] |= (full >> (i * nc)) & colmask
        cut = rowsides[0][-1] + 1
        cutcol = colsets[0].bit_length()
        if cut > rowsides[1][0] or (colsets[1] & -colsets[1]).bit_length() - 1 < cutcol:
            return intervals(rows)

        @lru_cache(None)
        def cost(m):
            if not m:
                return 0
            return 1 + cost(m & ~(((m & -m) << q) - 1))

        @lru_cache(None)
        def part(seq, a, b, paid):
            if cost(paid) > b:
                return False
            req = sum(1 << i for i, m in seq if cost(paid | m) > b)
            if cost(req) > a:
                return False
            seq = tuple((i, m) for i, m in seq if m & ~paid)
            if not seq:
                return True
            i, row = seq[0]
            return (
                a > 0 and part(tuple(w for w in seq if w[0] >= i + q), a - 1, b, paid)
            ) or part(seq[1:], a, b, paid | row)

        def choices(c):
            yield 0
            for start in range(max(0, c - q + 1), c):
                yield ((1 << q) - 1) << start

        transpose = [0] * nc
        for i, m in enumerate(rows):
            while m:
                low = m & -m
                transpose[low.bit_length() - 1] |= 1 << i
                m -= low
        columns = [[j for j in range(nc) if mask >> j & 1] for mask in colsets]
        for sr in choices(cut):
            for sc in choices(cutcol):
                a = rows_allowed - bool(sr)
                b = cols_allowed - bool(sc)
                if min(a, b) < 0:
                    continue
                bounds = []
                parts = []
                for rs, cs in zip(rowsides, columns):
                    seq = tuple((i, rows[i] & ~sc) for i in rs if not sr >> i & 1)
                    parts.append(seq)
                    rd = [0] * (b + 2)
                    cd = [0] * (a + 2)
                    for i, m in seq:
                        rd[min(b + 1, cost(m))] |= 1 << i
                    for j in cs:
                        if not sc >> j & 1:
                            cd[min(a + 1, cost(transpose[j] & ~sr))] |= 1 << j

                    def lower(arr):
                        mask = 0
                        out = []
                        for g in arr[:0:-1]:
                            mask |= g
                            out.append(cost(mask))
                        return out[::-1]

                    lb, dual = lower(rd), lower(cd)
                    x = 0
                    for k in range(b, -1, -1):
                        while x <= a and dual[x] > k:
                            x += 1
                        lb[k] = max(lb[k], x)
                    bounds.append(lb)
                for k in range(b + 1):
                    for x in range(bounds[0][k], a - bounds[1][b - k] + 1):
                        if part(parts[0], x, k, 0) and part(parts[1], a - x, b - k, 0):
                            return True
        return False

    def visit(nodes):
        m = full & ~(nodes[0][0] | nodes[1][0] | nodes[2][0])
        rows = [(m >> (i * nc)) & colmask for i in range(nr)]
        if not (feasible(rows) if subdiv == 1 else divided_intervals(rows)):
            return False
        opts = [i for i, v in enumerate(nodes) if v[1]]
        if not opts:
            return True
        i = max(opts, key=lambda i: nodes[i][0].bit_count())
        return any(visit(nodes[:i] + [c] + nodes[i + 1 :]) for c in nodes[i][1])

    return not visit(trees)
