from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "reference")]


class RoundThree(unittest.TestCase):
    def test_rational_coverage(self):
        from fractions import Fraction as Q
        from math import acos, atan, inf, nextafter
        from random import Random
        from rainbow import Scan, DipSet, Interval, intersect, cross, unit, dot
        r = Random(193811)
        band = (4, 0, 8)
        scan = Scan((8,22), (0,0,1), (3,0,4), (-4,4), constant=1, keep=lambda h:h==band)
        edge = Q(100,11)
        for delta in (-Q(1,10**18), 0, Q(1,10**18)):
            energy = edge + delta
            self.assertEqual(scan.band_map()[band].contains(energy), delta >= 0)
            self.assertEqual(bool(scan.dips(energy).angles), delta >= 0)
            self.assertEqual(any(i.contains(energy) for i in scan.invert(DipSet(),True)), delta < 0)

        # A constant line may have two accepted rational spellings. Their
        # midpoint remains uncovered when the reported band is intersected.
        constant = Scan((1,2),(1,0,0),(1,0,0),(0,1),constant=Q(1,3),
                        keep=lambda h:h==(4,0,0)).band_map()[(4,0,0)]
        exact = Q(4,3)
        rounded = Q(float(exact))
        for energy in (exact, rounded, (exact+rounded)/2):
            point = Interval(energy,energy)
            hit = energy in (exact,rounded)
            self.assertEqual(constant.contains(energy), hit)
            self.assertEqual(intersect(constant,point) is not None, hit)
            self.assertEqual(intersect(point,constant) is not None, hit)

        u, v = (1000,211,115), (1000,110,110)
        designs = [Scan((5,25),(0,0,-1),(11,52,6),(0,2*atan(1/19))),
                   Scan((5,25),cross(v,u),u,(0,acos(dot(unit(u),unit(v)))))]
        for _ in range(10):
            beam = tuple(r.randrange(1,9) for _ in range(3))
            axis = tuple(r.randrange(1,6) for _ in range(3))
            designs.append(Scan((2,8), axis, beam, (-r.random(),r.random()), constant=1))
        distinct_energies = set()
        for n, scan in enumerate(designs):
            energies = {Q(v) for i in scan.band_map().values() for v in (i.lo, i.hi)}
            for _, band in scan._bands_in_window:
                for cut in band._edges():
                    if cut.exact.is_Rational:
                        energies.add(Q(cut.exact))
                    else:
                        center = float(cut.ball)
                        for side in (-inf, inf):
                            q = Q(nextafter(center, side))
                            if scan.low <= q <= scan.high:
                                energies.add(q)
            # Give each design a different rational mesh in its window.
            energies.update(Q(scan.low) + Q(12*j+n,3049)*(Q(scan.high)-Q(scan.low))
                            for j in range(254))
            gaps = scan.gaps()
            for e in energies:
                dips = scan.dips(e)
                self.assertEqual(any(i.contains(e) for i in gaps), not (dips.whole or dips.angles),
                                 (e, scan.start, scan.end))
            distinct_energies.update(energies)
        self.assertGreater(len(distinct_energies), 2000)
