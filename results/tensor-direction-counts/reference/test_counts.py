import math
import unittest
from fractions import Fraction
import mpmath as mp
import sympy as s

from .saxs import saxs, ordinary_worst, X
from .texture import texture, minimum_subsets, gram


class AngularTests(unittest.TestCase):
    def test_finite_views(self):
        b = [(1, 0, 0), (0, 1, 0), (-2, 0, 0)]
        v = saxs(2, (0, 0, 1), b)
        self.assertEqual((v["rank"], v["count"]), (5, 2))
        self.assertEqual(v["multipliers"], [(0, 0, 0)])
        ratio = s.cancel(v["factor"] / (X[0] * X[1]))
        self.assertTrue(ratio.is_number and ratio != 0)
        self.assertEqual(saxs(2, (1, 2, 3), b)["rank"], 0)
        self.assertEqual(saxs(2, (0, 0, 0), b + [(1, 1, 1)])["rank"], 6)
        self.assertEqual(saxs(2, (0, 0, 0), cones=[((1, 0, 0), 0)])["rank"], 6)

    def test_axis_circle_tangent(self):
        a = (0, 0, 1)
        self.assertEqual(saxs(4, a, cones=[(a, 0)])["count"], math.inf)
        ring = [(a, Fraction(1, 2))]
        for k, m in [(a, 0), ((1, 0, 1), 1), ((1, 0, 0), 2)]:
            self.assertEqual(saxs(4, k, cones=ring + ring)["count"], m)
        # A finite extra exposure duplicates one of the two roots.
        self.assertEqual(saxs(4, (1, 0, 0), [(0, 1, 1)], ring)["count"], 2)
        self.assertEqual(ordinary_worst([(1, i, 0) for i in range(6)]), 1)
        both = [((1, 0, 0), Fraction(1, 2)), ((0, 1, 0), Fraction(1, 2))]
        bisector = saxs(2, (1, 1, 0), cones=both)
        self.assertEqual((bisector["count"], bisector["rank"]), (1, 3))
        with self.assertRaises(ValueError):
            saxs(2, a, cones=[((0, 0, 0), 0)])

    def test_reflection_menu(self):
        h = [(0, 0, 1), (0, 0, 2)]
        blocks, c = texture(h, 6, "D6")
        self.assertEqual(c, mp.inf)
        v = blocks[6]
        self.assertEqual(v["hidden"], 13)
        self.assertEqual(len(v["null"]), 1)
        self.assertEqual(
            gram(6, h, v["anchors"], "D6", Fraction(3, 8)) * v["null"][0], s.zeros(2, 1)
        )
        self.assertEqual(minimum_subsets(h, 6, "D6"), [(0,), (1,)])
        self.assertEqual(texture(h, 6, "D6", "D6")[0][6]["hidden"], 2)
        self.assertEqual(texture([], 0, "O")[0][0]["hidden"], 1)
        with self.assertRaises(ValueError):
            texture([(0, 0, 0)], 4, "O")
        with self.assertRaises(ValueError):
            texture(h, 5, "O")

    def test_designs(self):
        from schedules import AXES

        self.assertEqual(ordinary_worst(AXES[:5]), 3)
        for group, poles, expected in [
            ("O", [(1, 0, 0), (1, 1, 1)], 5.596402913382964),
            ("D6", [(1, 1, 0), (1, 0, 1), (1, 0, 2), (1, 1, 2)], 13.962027074292354),
        ]:
            blocks, condition = texture(poles, 22, group)
            self.assertTrue(all(v["hidden"] == 0 for v in blocks.values()))
            self.assertAlmostEqual(float(condition), expected, places=12)

    def test_metric_node(self):
        # P2(z/r)=0 exactly at the magic angle for this reciprocal metric.
        d, cond = texture([(1, 0, 1)], 2, "D6", eta=Fraction(2, 3))
        self.assertEqual((d[2]["rank"], d[2]["hidden"], cond), (0, 5, mp.inf))
        self.assertEqual(texture([(1, 0, 1)], 2, "D6")[0][2]["rank"], 5)

    def test_fibre_measurement(self):
        # f(g)=Re[(g^-1 s)_x+i(g^-1 s)_y]^6 (power inside real part).
        # s fixed at lab z, R_samp sends z to r at cos(theta)=3/5.
        with mp.workdps(65):
            t = mp.mpf(3) / 5
            for polar, az in [(0, 0), (mp.pi / 2, mp.pi / 6)]:
                vals = []
                for j in range(16):
                    p = 2 * mp.pi * j / 16
                    # g=Ry(theta) Rz(p) (Rz(az) Ry(polar))^T.
                    x = -mp.sqrt(1 - t * t) * mp.cos(p)
                    y = mp.sqrt(1 - t * t) * mp.sin(p)
                    xx = mp.cos(polar) * x + mp.sin(polar) * t
                    vals.append(mp.re((mp.exp(1j * az) * (xx + 1j * y)) ** 6))
                predicted = mp.legendre(6, t) * mp.cos(6 * az) * mp.sin(polar) ** 6
                self.assertLess(abs(sum(vals) / 16 - predicted), mp.mpf("1e-60"))

    def test_ray_measurement(self):
        # Periodic f(r,q)=cos(z) q_x q_y. Exact integration on integer rays:
        # r=t b, t in [0,2pi]. Two beam planes give zero, a third detects it.
        t = s.symbols("t", real=True)
        for b, q, expected in [
            ((1, 0, 0), (0, 1, 1), 0),
            ((0, 1, 0), (1, 0, 1), 0),
            ((1, -1, 0), (1, 1, 0), 1),
            ((0, 0, 1), (1, 1, 0), 0),
        ]:
            self.assertEqual(sum(x * y for x, y in zip(b, q)), 0)
            self.assertEqual(
                s.integrate(s.cos(t * b[2]) * q[0] * q[1], (t, 0, 2 * s.pi))
                / (2 * s.pi),
                expected,
            )
