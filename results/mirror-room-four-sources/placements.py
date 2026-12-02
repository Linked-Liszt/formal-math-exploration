"""Whole-placement cross-check using exact branching on four-spoke fan profiles.

Run beside verify.py. Intended for M=2,3,4 (at most two extra arrows).
"""
from functools import lru_cache
from itertools import product

from verify import DIR, FANS, add


def canonical(sites):
    images = []
    for swap, a, b in product(range(2), (-1, 1), (-1, 1)):
        points = [(a*(y if swap else x), b*(x if swap else y)) for x, y in sites]
        x0, y0 = min(points)
        images.append(tuple(sorted((x-x0, y-y0) for x,y in points)))
    return min(images)


def placements(n, radius):
    offsets = [(a,b) for a,b in product(range(-radius,radius+1), repeat=2)
               if 0 < abs(a)+abs(b) <= radius]
    sets = {((0,0),)}
    for _ in range(n-1):
        larger = set()
        for sites in sets:
            frontier = {add(p,d) for p in sites for d in offsets} - set(sites)
            larger.update(canonical((*sites,q)) for q in frontier)
        sets = larger
    return sorted(sets)


@lru_cache(None)
def repairs(profile, remaining):
    ways = set()
    for allowed in FANS:
        if any(v and v!=w for v,w in zip(profile,allowed)):
            continue
        new = frozenset((i,w) for i,(v,w) in enumerate(zip(profile,allowed))
                        if v!=w)
        if len(new)<=remaining:
            ways.add(new)
    return sorted((s for s in ways if not any(t < s for t in ways)),
                  key=lambda s: (len(s), sorted(s)))


def viable(sources, budget, statistics):
    fixed = frozenset((s,add(s,d)) for d in DIR for s in sources)
    seen = set()

    def search(arrows, left):
        if arrows in seen:
            return False
        seen.add(arrows)
        statistics[0] += 1
        adj = {}
        for p,q in arrows:
            if (q,p) in arrows:
                return False
            adj.setdefault(p,set()).add(q)
            adj.setdefault(q,set()).add(p)
        unseen = set(adj)
        components = 0
        while unseen:
            components += 1
            todo = [unseen.pop()]
            while todo:
                neighbours = adj[todo.pop()] & unseen
                unseen -= neighbours
                todo.extend(neighbours)
        if len(arrows) != len(adj)-components or components-1 > left:
            return False
        for p in sorted(adj.keys()-set(sources)):
            profile = tuple(2 if (p,add(p,d)) in arrows else
                            1 if (add(p,d),p) in arrows else 0 for d in DIR)
            if profile not in FANS:
                for repair in repairs(profile, left):
                    new = set()
                    for i,w in repair:
                        q = add(p,DIR[i])
                        new.add((p,q) if w==2 else (q,p))
                    if search(arrows | new, left-len(new)):
                        return True
                return False
        if components==1:
            return True
        if left:
            # Extend at a current site. A larger connected completion must
            # contain such an edge, even when the current forest is disconnected.
            for p in adj:
                for d in DIR:
                    q = add(p,d)
                    if q not in adj[p]:
                        for arrow in ((p,q),(q,p)):
                            if search(arrows | {arrow}, left-1):
                                return True
        return False

    return search(fixed, budget)


def main():
    for n in (2,3,4):
        k = n-2
        configurations = placements(n, k+2)
        statistics = [0]
        hits = sum(viable(s,k,statistics) for s in configurations)
        print(f'M={n} placements={len(configurations)} nodes={statistics[0]} '
              f'viable={hits}', flush=True)
        assert hits==0
        assert viable(tuple((2*j,0) for j in range(n)), n-1, [0])


if __name__ == '__main__':
    main()
