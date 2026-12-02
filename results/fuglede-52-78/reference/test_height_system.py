import json
import unittest
from pathlib import Path
from height_system import basis, first_failed_moment

class HeightCodeTest(unittest.TestCase):
    def test_catalog(self):
        total=0
        for path in (Path(__file__).resolve().parents[1]/'census').glob('*.json'):
            for r in json.loads(path.read_text())['affine_classes']:
                if r['fiber']!=1:continue
                points=[divmod(i,13) for i,w in enumerate(bytes.fromhex(r['grid'])) if w]
                anchors,vecs=basis(points)
                self.assertEqual(len(vecs),21)
                self.assertEqual(first_failed_moment(points,[x+2*y for x,y in points]),None)
                for v in vecs:
                    self.assertTrue(all(v[a]==0 for a in anchors))
                    for i in range(7):
                        for j in range(7-i):
                            self.assertEqual(sum(x**i*y**j*h for (x,y),h in zip(points,v))%13,0)
                self.assertIsNotNone(first_failed_moment(points,[1]+[0]*51))
                total+=1
        self.assertEqual(total,47)
    def test_invalid(self):
        with self.assertRaises(ValueError):
            basis([(0,0)]*52)
