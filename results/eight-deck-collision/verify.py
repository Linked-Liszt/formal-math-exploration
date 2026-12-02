"""Check the exhibited binary decks, pure products and reversal classification exactly."""
from itertools import product
from math import comb, prod

# Every unordered minimal pair through order eight. Order nine lists witnesses only.
PAIRS = {
    1: [
        ("10", "01"),
    ],
    2: [
        ("1001", "0110"),
    ],
    3: [
        ("1000110", "0110001"),
        ("1001110", "0111001"),
    ],
    4: [
        ("100010110001", "011000100110"),
        ("100011010001", "011001000110"),
        ("100110111001", "011100101110"),
        ("100111011001", "011101001110"),
    ],
    5: [
        ("1000011100000110", "0110000011100001"),
        ("1001111100011110", "0111100011111001"),
    ],
    6: [
        ("100001110000010110000011100001", "011000001110000100011100000110"),
        ("100001110000011010000011100001", "011000001110001000011100000110"),
        ("100111110001110111100011111001", "011110001111100101111100011110"),
        ("100111110001111011100011111001", "011110001111101001111100011110"),
    ],
    7: [
        ("100010101100010010110010001101010001011001000110", "011000100110100010101100010011010010001101010001"),
        ("100011001100010011010010001100110001011000100110", "011001000110100011001100010010110010001100110001"),
        ("100011001100010100110010001101001001011000100110", "011001000110100100101100010011001010001100110001"),
        ("100110111001011011010011101100110101110011001110", "011100110011101011001101110010110110100111011001"),
        ("100110111001011100110011101101001101110011001110", "011100110011101100101101110011001110100111011001"),
        ("100111011001011101010011101100101101110010101110", "011101010011101101001101110010101110100110111001"),
    ],
    8: [
        ("1000101011000100101100100011010100010101100010011010010001101010001", "0110001001101000101100010101100010100011010100011010001011001000110"),
        ("1001110110010111010011101010011101011100101011100101110100110111001", "0111010100111011010011011100101011101010011101100101101110010101110"),
    ],
    9: [
        ("1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110", "0110001110001101010101011000110101010101100011100011010101010101010101100011010101011000111000110101010110001"),
        ("1001110001110010101010100111001010101010011100011100101010101010101010011100101010100111000111001010101001110", "0111001010101001110001110010101010011100101010101010101010011100011100101010101001110010101010100111000111001"),
    ],
}


def embeddings(word, pattern):
    """Extend embeddings of successive pattern prefixes, using each index at most once."""
    count = [1] + [0] * len(pattern)
    for bit in word:
        for j in range(len(pattern), 0, -1):
            if bit == pattern[j - 1]:
                count[j] += count[j - 1]
    return count[-1]


def deck(word, k):
    return [embeddings(word, p) for p in product("01", repeat=k)]


def check_pair(x, y, k):
    if x == y or len(x) != len(y) or len(x) < k or set(x + y) - set("01"):
        raise ValueError("expected two different binary words of equal length >= k")
    a, b = deck(x, k), deck(y, k)
    if sum(a) != comb(len(x), k) or a != b:
        raise ValueError("deck mismatch")


def difference(x, y):
    return [int(a)-int(b) for a, b in zip(x, y)]


def factor_steps(d):
    """Extract the least positive exponent in a product of (1-z^a)."""
    steps = []
    while d != [1]:
        a = next(i for i in range(1, len(d)) if d[i])
        steps.append(a)
        q = d.copy()
        for i in range(a, len(d)):
            q[i] += q[i-a]
        assert not any(q[-a:])
        d = q[:-a]
    return steps


def pure(steps):
    d = [1]
    for a in steps:
        d = [x-y for x, y in zip(d+[0]*a, [0]*a+d)]
    return d


def separator(x, y, k):
    for p in product("01", repeat=k):
        a, b = embeddings(x,p), embeddings(y,p)
        if a != b:
            return "".join(p), a, b
    raise AssertionError("expected distinct decks")


def trimmed_lifts(x, y):
    """Positive-word reductions of x C^{-1} y and y C^{-1} x at their seams."""
    def seams(a, b):
        return {b[:i]+a[len(a)-j:]: a[:len(a)-j]+b[i:]
                for i in range(len(b)+1) for j in range(len(a)+1)}
    first, second = seams(x,y), seams(y,x)
    return {(first[c],second[c]) for c in first.keys() & second.keys()
            if first[c] != second[c]}


def main():
    for k, pairs in PAIRS.items():
        rows = set()
        for x, y in pairs:
            check_pair(x, y, k)
            assert x[0] == "1" and y[0] == "0"
            assert (x == y[::-1]) == (k % 2 == 1)
            steps = tuple(factor_steps(difference(x,y)))
            assert len(steps) == k and pure(steps) == difference(x,y)
            delta = sum(comb(i,k)*v for i,v in enumerate(difference(x,y)))
            assert delta == (-1)**k * prod(steps)
            rows.add(steps)
        assert len(rows) == 1
        assert len({w for pair in pairs for w in pair}) == 2*len(pairs)
        assert len({tuple(deck(x,k)) for x,_ in pairs}) == len(pairs)
        print(k, len(x), len(pairs), next(iter(rows)))
    for x, y in PAIRS[8]:
        assert x == x[::-1] and y == y[::-1]
        print("length-67 nine-deck separator", separator(x,y,9))
    for x, y in PAIRS[9]:
        check_pair(x,y,8)
    # Borwein-Mossinghoff Table 1, m=9: the polynomial itself is antisymmetric.
    d = pure([1,2,3,4,5,6,7,9,11])
    w = "".join("1" if a == 1 else "0" for a in d)
    assert difference(w,w[::-1]) == d
    assert all(sum(a*comb(i,j) for i,a in enumerate(d)) == 0 for j in range(9))
    print("length-49 moment false positive", separator(w,w[::-1],8))
    lifts = [min(len(a) for x,y in PAIRS[k] for a,b in trimmed_lifts(x,y))
             for k in range(1,9)]
    print("shortest tested seam lifts", lifts)
    tm, comp = "0", "1"
    for k in range(1,10):
        tm, comp = tm+comp, comp+tm
        if k in (8,9):
            check_pair(tm,comp,k)
    x, y = PAIRS[8][0]
    try:
        check_pair(x, y[1]+y[0]+y[2:], 8)
    except ValueError as e:
        assert str(e) == "deck mismatch"
    else:
        raise AssertionError("failed to reject adjacent swap")


if __name__ == "__main__":
    main()
