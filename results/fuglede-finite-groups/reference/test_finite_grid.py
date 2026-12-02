import unittest
from itertools import combinations, product
from finite_grid import find_spectrum, find_tiling_complement, is_spectrum


class PrimeGridTest(unittest.TestCase):
    def test_all_nonempty_subsets_of_order_nine(self):
        grid = list(product(range(3), repeat=2))
        for n in range(1, 10):
            for a in combinations(grid, n):
                b = find_spectrum(3, a)
                t = find_tiling_complement(3, a)
                self.assertEqual(b is not None, t is not None)
                if b is not None:
                    self.assertTrue(is_spectrum(3, a, b))
                    self.assertCountEqual(
                        [tuple((u+v) % 3 for u, v in zip(x, y)) for x in a for y in t],
                        grid,
                    )

    def test_published_dimension_four_boundary(self):
        p, n = 13, 2
        a = [(k*k, k, k, -1) for k in range(p)]
        a += [(n*k*k, n*k, k, -n) for k in range(p)]
        b = [(0, 2*k, 0, k*k) for k in range(p)]
        b += [(1, 0, -2*n*k, n*k*k) for k in range(p)]
        self.assertTrue(is_spectrum(p, a, b))
        self.assertTrue(is_spectrum(p, b, a))
        self.assertIsNone(find_tiling_complement(p, a))
        b[0] = (0, 0, 0, 1)
        self.assertFalse(is_spectrum(p, a, b))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            find_spectrum(5, [(0,), (5,)])
        with self.assertRaises(ValueError):
            find_tiling_complement(4, [(0,)])
        self.assertIsNone(find_spectrum(5, [(0,), (1,)]))


if __name__ == '__main__':
    unittest.main()
