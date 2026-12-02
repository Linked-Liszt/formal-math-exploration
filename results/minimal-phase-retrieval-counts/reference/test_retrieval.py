import json
import unittest
from pathlib import Path

import sympy as s

from retrieval import certify, paulis, projection_family, decode_projection_data

HERE = Path(__file__).resolve().parents[1]


def observations(family, x):
    return [(x.H * a * x)[0].expand() for a in family]


class TestRetrieval(unittest.TestCase):
    def collision(self, family, field):
        status, (x,y) = certify(family, field)
        self.assertEqual(status, 'collision')
        self.assertNotEqual(x*x.H, y*y.H)
        self.assertEqual(observations(family,x),observations(family,y))

    def test_real(self):
        for k in (2,3,4,5):
            family = projection_family(k)
            self.assertEqual(len(family), 4*k-2)
            self.assertTrue(all(a.T == a and a*a == a and a.trace() == k for a in family))
            self.assertEqual(certify(family[::-1], 'real')[0], 'injective')
        data = [s.Matrix(a) for a in json.loads((HERE/'projections.json').read_text())]
        self.assertEqual(data,projection_family(3))
        x = s.Matrix([1,2,-1,0,3,1])
        self.assertEqual(observations(data,x),observations(data,-x))
        self.assertTrue(all(v.is_Rational and v >= 0 for v in observations(data,x)))
        self.collision([s.diag(1,1,1,0,0,0)],'real')

    def test_inverse(self):
        data = projection_family(3)
        for p in ([0,0,0], [2+s.I,0,0], [0,s.I,0], [1,2+s.I,0],
                  [1,2+3*s.I,-1+s.I], [1+s.I,-3,2+s.I], [0,0,-s.I]):
            x = s.Matrix([s.re(z) for z in p]+[s.im(z) for z in p])
            q = s.Matrix(decode_projection_data(data,observations(data,x)))
            self.assertTrue(q == s.Matrix(p) or q == -s.Matrix(p))
        with self.assertRaises(ValueError):
            decode_projection_data(data,[-1]*10)

    def test_complex(self):
        words = paulis()
        names = json.loads((HERE/'pauli.json').read_text())
        family = [words[w] for w in names]
        self.assertEqual(certify(family, 'complex')[0], 'injective')
        self.assertEqual(certify([family[0]+family[1]]+family[1:], 'complex')[0],
                         'injective')
        for j in range(10):
            self.collision(family[:j]+family[j+1:],'complex')
        x = s.Matrix([1,s.I,1+s.I,2])
        readings = observations(family,x)
        self.assertEqual(readings,observations(family,s.I*x))
        self.assertEqual(sum(q*q for q in readings),2*(x.H*x)[0].expand()**2)
        self.assertEqual(certify([s.eye(3)], 'complex')[0], 'unknown')
        with self.assertRaises(ValueError):
            certify([s.Matrix([[0,s.I],[0,0]])],'complex')


if __name__ == '__main__':
    unittest.main()
