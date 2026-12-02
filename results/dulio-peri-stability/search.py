"""Single-core exhaustive search. The reported boxes use under 1 GiB."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import sys

from verify import classify, counts


def boxmask(stride, left, right, bottom, top):
    row = ((1 << (right - left + 1)) - 1) << left
    return sum(row << (y * stride) for y in range(bottom, top + 1))


def crosses(p, q):
    a, b, c, d = p
    A, B, C, D = q
    return (a < A < B < b and C < c < d < D) or (A < a < b < B and c < C < D < d)


def one_side_larger(p):
    a, b, c, d = p
    return [(a-1, b, c, d), (a, b+1, c, d), (a, b, c-1, d), (a, b, c, d+1)]


@lru_cache(None)
def normalized(w, h):
    """Generate every strict set whose bounding box is exactly w by h."""
    boxes = [(a, b, c, d) for a, b in combinations(range(w), 2)
             for c, d in combinations(range(h), 2)]
    masks = {p: boxmask(w, *p) for p in boxes}
    canvas = (1 << (w * h)) - 1
    rows = [boxmask(w, 0, w-1, y, y) for y in range(h)]
    cols = [boxmask(w, x, x, 0, h-1) for x in range(w)]
    forbidden = {}
    for p in boxes:
        a, b, c, d = p
        allowed = boxmask(w, a, b, 0, h-1) | boxmask(w, 0, w-1, c, d)
        forbidden[p] = canvas ^ allowed
    # Expanding a filled inscribed rectangle preserves its corner test.
    extensions = {p: [masks[q] for q in one_side_larger(p) if q in masks] for p in boxes}
    seen = set()
    valid = set()

    def consider(shape):
        if shape in seen:
            return
        seen.add(shape)
        if any(not shape & edge for edge in (rows[0], rows[-1], cols[0], cols[-1])):
            return
        maximal = [p for p in boxes if shape & masks[p] == masks[p]
                   and not shape & forbidden[p]
                   and not any(shape & ext == ext for ext in extensions[p])]
        if not maximal or not all(crosses(p, q) for p, q in combinations(maximal, 2)):
            return
        cover = 0
        for p in maximal:
            cover |= masks[p]
        for line in rows + cols:
            if shape & line == line:
                cover |= line
        if cover == shape:
            valid.add(shape)

    def chain(base, blocked, choices):
        for i, p in enumerate(choices):
            new_base = base | masks[p]
            new_blocked = blocked | forbidden[p]
            shapes = {new_base}
            for line in rows + cols:
                if line & new_blocked or line & new_base == line:
                    continue
                shapes.update([s | line for s in shapes])
            for s in shapes:
                consider(s)
            chain(new_base, new_blocked, [q for q in choices[i+1:] if crosses(p, q)])

    chain(0, 0, boxes)
    return valid


def placed(width, height):
    result = []
    for w in range(2, width + 1):
        for h in range(2, height + 1):
            for s in normalized(w, h):
                row_mask = (1 << w) - 1
                base = sum(((s >> (y*w)) & row_mask) << (y*width) for y in range(h))
                result.extend(base << (y*width + x) for x in range(width-w+1)
                              for y in range(height-h+1))
    return sorted(result)


def transforms(mask, w, h):
    points = [(i % w, i // w) for i in range(w*h) if mask >> i & 1]
    orientations = [points]
    if w == h:
        orientations.append([(y, x) for x, y in points])
    for oriented in orientations:
        for flip_x, flip_y in product((False, True), repeat=2):
            reflected = [(w-1-x if flip_x else x, h-1-y if flip_y else y)
                         for x, y in oriented]
            yield sum(1 << (y*w + x) for x, y in reflected)


def pairs(w, h):
    masks = placed(w, h)
    print("box", w, h, "sets", len(masks), flush=True)
    if len(masks) < 2:
        print("No distinct pairs")
        return

    lines = ([boxmask(w, 0, w-1, y, y) for y in range(h)]
             + [boxmask(w, x, x, 0, h-1) for x in range(w)])
    # XOR/popcount on disjoint unary fields computes the exact L1 distance.
    def signature(mask):
        fields = [(1 << (mask & line).bit_count()) - 1 for line in lines]
        return sum(field << (k * max(w, h)) for k, field in enumerate(fields))

    signatures = {s: signature(s) for s in masks}
    best_excess = None
    best_ratio = (0, 1)
    checked = 0
    for s in masks:
        if s != min(transforms(s, w, h)):
            continue
        first_signature = signatures[s]
        for t, second_signature in signatures.items():
            if s == t:
                continue
            difference = (s ^ t).bit_count()
            delta = (first_signature ^ second_signature).bit_count()
            checked += 1
            excess = difference - delta
            if best_excess is None or excess > best_excess:
                best_excess = excess
                excess_pair = (s, t, difference, delta)
            if difference * best_ratio[1] > best_ratio[0] * delta:
                best_ratio = difference, delta
                ratio_pair = (s, t, difference, delta)
    print("checks", checked, "best", best_excess, excess_pair, "ratio", ratio_pair, flush=True)


def check_minimality():
    """See NOTES for the coordinate compression and one-rectangle reduction."""
    stride = 15
    found = defaultdict(set)
    for w, h in product(range(2, stride+1), repeat=2):
        rows = [boxmask(stride, 0, w-1, y, y) for y in range(h)]
        cols = [boxmask(stride, x, x, 0, h-1) for x in range(w)]
        for rect_w in range(2, min(w, 4) + 1):
            for rect_h in range(2, min(h, 8 // rect_w) + 1):
                for x, y in product(range(w-rect_w+1), range(h-rect_h+1)):
                    shapes = {boxmask(stride, x, x+rect_w-1, y, y+rect_h-1)}
                    for line in rows + cols:
                        if line.bit_count() <= 8:
                            shapes.update([s | line for s in shapes if (s | line).bit_count() <= 8])
                    for s in shapes:
                        if all(s & edge for edge in (rows[0], rows[-1], cols[0], cols[-1])):
                            found[s.bit_count()].add(s)
    valid = {}
    for k, masks in sorted(found.items()):
        shapes = [{(i % stride, i // stride) for i in range(s.bit_length()) if s >> i & 1}
                  for s in sorted(masks)]
        valid[k] = [points for points in shapes if classify(points)[1]]
        print(k, len(valid[k]), flush=True)

    checked = 0
    best = None
    for size_e, candidates_e in valid.items():
        for size_f, candidates_f in valid.items():
            if size_e > size_f or size_e + size_f > 12:
                continue
            for e in candidates_e:
                for f in candidates_f:
                    offsets_x = {x - u for x, _ in e for u, _ in f}
                    offsets_y = {y - v for _, y in e for _, v in f}
                    for dx, dy in product(offsets_x, offsets_y):
                        shifted = {(x + dx, y + dy) for x, y in f}
                        if e == shifted:
                            continue
                        difference, row_error, col_error = counts(e, shifted)
                        excess = difference - row_error - col_error
                        checked += 1
                        best = excess if best is None else max(best, excess)
                        assert excess <= 0, (e, shifted)
    print("distinct alignment checks", checked, "maximum excess", best, flush=True)


if __name__ == "__main__":
    for arg in sys.argv[1:] or ["4x3"]:
        if arg == "--minimality":
            check_minimality()
        else:
            n, m = map(int, arg.split("x"))
            pairs(n, m)
