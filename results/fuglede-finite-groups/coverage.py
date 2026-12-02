"""Check manifest coverage without using the orbit representatives of verify.py. CHORD masks must be zero and PROFILE masks include vertical."""
from collections import defaultdict
from math import comb
from pathlib import Path


def bound_from_manifest(p, manifest):
    if not __debug__:
        raise ValueError("Mask coverage requires Python assertions (omit -O and -OO).")
    # Store every image under translations, nonzero dilations, and inversion.
    # Containment in PGL suffices. No assumption that these generate PGL is needed.
    permutations = [[(x+1)%p for x in range(p)] + [p],
                    [p] + [pow(x,-1,p) for x in range(1,p)] + [0]]
    permutations.extend([[a*x%p for x in range(p)]+[p] for a in range(2,p)])
    covered = defaultdict(dict)
    chord = None
    for entry in manifest.splitlines():
        name, _, _, status, verdict = entry.split()
        if (status, verdict) != ('s', 'VERIFIED'):
            raise ValueError('missing checker verdict')
        prime, kind, number, bits = name.split('-')
        if int(prime) != p:
            raise ValueError('wrong prime')
        n, bits = int(number), int(bits)
        if kind == 'chord':
            if bits != 0:
                raise ValueError("CHORD requires a zero mask")
            chord = n-1
            continue
        if kind == 'profile' and not bits & (1 << p):
            raise ValueError('PROFILE requires the vertical direction in its mask')
        if kind not in ('profile','cap') or not 0 < bits < 1 << (p+1):
            raise ValueError('invalid case kind or slope mask')
        orbit = {bits}
        unseen = [bits]
        while unseen:
            src = unseen.pop()
            for transform in permutations:
                dst = sum(1<<t for i,t in enumerate(transform) if src & (1<<i))
                if dst not in orbit:
                    unseen.append(dst)
                    orbit.add(dst)
        for m in orbit:
            # Strongest certified exclusion for this literal mask.
            old = covered[m].get(kind,n)
            covered[m][kind] = (max if kind=='profile' else min)(old,n)
    h = p-1
    for n in range(min(7,h),3,-1):
        for bits in range(1<<(p+1)):
            k = bits.bit_count()
            if k>p-2 or k*(n//2)<comb(n,2):
                continue
            bounds = covered[bits]
            if bounds.get('cap',p+1)>n and bounds.get('profile',-1)<h:
                raise ValueError(('slice without certificate',p,h,n,bits))
        h=n-1
        if h<=4:break
    if h<=3:
        assert (p+1)*h<4*p
        return
    for bits in range(1<<(p+1)):
        if 5<=bits.bit_count()<=p-2 and covered[bits].get('profile',-1)<h:
            raise ValueError(('pencil without certificate',p,h,bits))
    assert chord is not None and chord*(3*p+4)<p*(2*p-1)


if __name__=='__main__':
    base=Path(__file__).resolve().parent/'certificates'
    for prime in (5,11,13):
        bound_from_manifest(prime,(base/f'manifest-{prime}.txt').read_text())
        print(f'All literal masks covered at {prime}.')
