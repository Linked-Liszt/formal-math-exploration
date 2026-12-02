"""Run with the repository solver environment active. Work files live under the run scratch."""
import json,sys,unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from reference.solver import instance,solve
from reference.switch import pair,prescribed_triple
from verify import verify,scan
from controls import actual, main, theorem_two, figure_one
from classify import fill


class Test(unittest.TestCase):
    def test_input(self):
        with self.assertRaises(ValueError): instance([(0,0),(0,0)],(0,3,0,3))
        with self.assertRaises(ValueError): instance([(0,0)],(1,0,0,0))

    def test_certificates(self):
        root=Path(__file__).resolve().parents[1]
        for p in root.glob('*.json'):
            w=json.loads(p.read_text())
            if 'red' in w:
                self.assertEqual(verify(w),len(w['sources']))
            elif p.stem.startswith(('box','occupied')):
                for entry in w.values():
                    actual(*([tuple(q) for q in entry[k]] for k in ('A','B','sources')))
        w=json.loads((root/'seven.json').read_text())
        w['red'][0][0]+=1
        with self.assertRaises(AssertionError): verify(w)
        main(); theorem_two(); figure_one()

    def test_triple(self):
        for ps in [[(0,0),(1,0),(0,1)],[(17,6),(4,1),(-33,5)],
                   [(10**30,19),(2,0),(3,-50)]]:
            self.assertEqual(verify(prescribed_triple(ps)),3)
        with self.assertRaises(ValueError): prescribed_triple([(0,0),(1,1),(2,2)])
        w=prescribed_triple([(0,0),(1,0),(0,1)])
        all_sites=fill(w['red']+w['blue'])
        f,g=({q for q in all_sites if obj.contains(q)} for obj in pair(w))
        self.assertEqual((len(all_sites),len(f),len(g)),(90,87,87))
        actual(f,g,w['sources'])
        from elliptic import sharp_examples,triple_on_line
        for n,w in sharp_examples(): self.assertEqual(verify(w),n)
        self.assertEqual(verify(triple_on_line(),3),7)

    def test_forward_counts(self):
        w=dict(red=[(0,0),(3,3)],blue=[(3,0),(0,3)])
        for obj in pair(w):
            sites=[p for p in product(range(4),repeat=2) if obj.contains(p)]
            for p in [(-7,6),(0,0),(2,2),(9,9)]:
                for u in [(1,0),(0,-2),(-3,3),(3,6)]:
                    dx,dy=u
                    for ray in (True,False):
                        expected=sum((x-p[0])*dy==(y-p[1])*dx and
                                     (not ray or (x-p[0])*dx+(y-p[1])*dy>=0)
                                     for x,y in sites)
                        self.assertEqual(obj.count(p,u,ray),expected)

    def test_fixed_source_solver(self):
        # Compare directly against every convex subset on a 3x3 box.
        grid=list(product(range(3),repeat=2))
        sets=[]
        for mask in range(1<<len(grid)):
            f={p for i,p in enumerate(grid) if mask>>i&1}
            if fill(f)==f: sets.append(f)
        scratch=Path(__file__).resolve().parents[3]/'.scratch'/'seven-point-xrays'
        scratch.mkdir(parents=True,exist_ok=True)
        with TemporaryDirectory(dir=scratch) as work:
            cases=[([(0,0),(2,2)],'all'),([(-3,0),(7,0)],'exterior'),
                   ([(0,0),(1,0),(0,1)],'all'),([(0,0),(1,0),(2,0),(5,0)],'avoid'),
                   ([(i,0) for i in range(7)],'avoid'),([(10**15,37)],'all')]
            for i,(ps,mode) in enumerate(cases):
                seen=set()
                collision=False
                for f in sets:
                    if mode!='all' and f.intersection(ps): continue
                    if mode=='avoid' and any(y==0 for x,y in f): continue
                    sig=tuple(frozenset(scan(f,p).items()) for p in ps)
                    if sig in seen: collision=True;break
                    seen.add(sig)
                result=solve(ps,(0,2,0,2),Path(work)/str(i),mode)
                self.assertEqual(isinstance(result,tuple),collision)
                if collision: actual(*result,ps)
                else: self.assertTrue(result.is_file())


if __name__=='__main__': unittest.main()
