import unittest
from spectral import analyze

class TestSpectral(unittest.TestCase):
    def test_tile(self):
        e=[(x,x*x,x**3) for x in range(5)]
        # Tiling complement is x=0. Its 25 translates fill each x-fiber.
        result=analyze(5,3,e)
        self.assertTrue(result['spectral'])
        self.assertIn((1,0,0),result['uniform_normals'])

    def test_published(self):
        p,n=13,2
        e=[(k*k,k,k,-1) for k in range(p)]+[(n*k*k,n*k,k,-n) for k in range(p)]
        b=[(0,2*k,0,k*k) for k in range(p)]+[(1,0,-2*n*k,n*k*k) for k in range(p)]
        result=analyze(p,4,e,b)
        self.assertTrue(result['spectral'])
        self.assertEqual(result['failures'],[])
        self.assertEqual(analyze(p,4,b,e)['failures'],[])
        b[0]=(0,0,0,1)
        self.assertFalse(analyze(p,4,e,b)['spectral'])

    def test_excluded_cardinalities(self):
        for m in (3,4,6,8,9):
            points=[(x,y,x*y) for x in range(13) for y in range(m)]
            result=analyze(13,3,points)
            self.assertFalse(result['spectral'])
            self.assertTrue(any('excluded by' in f for f in result['failures']))

    def test_four_layers(self):
        e=[(x,x*x,s) for s in range(4) for x in range(13)]
        result=analyze(13,3,e)
        self.assertFalse(result['spectral'])
        self.assertIn("size-52 maximum plane height outside eight to ten", result['failures'])

    def test_reject(self):
        with self.assertRaises(ValueError):
            analyze(5,3,[(0,0),(5,0)])
        self.assertFalse(analyze(5,1,[(0,),(1,)])['spectral'])
        self.assertFalse(analyze(13,3,[(x,y,0) for x in range(13) for y in range(3)])['spectral'])


class AdaptedPositive(unittest.TestCase):
    def test_unrestricted_frequencies(self):
        e=[(x,(x**7+3*x+2)%13,0) for x in range(13)]
        answer=analyze(13,3,e)
        self.assertTrue(answer['spectral'])
        b=answer['candidate_spectrum']
        from itertools import combinations
        for u,v in combinations(b,2):
            dots=[sum((i-j)*t for i,j,t in zip(u,v,x))%13 for x in e]
            self.assertEqual(sorted(dots),list(range(13)))
