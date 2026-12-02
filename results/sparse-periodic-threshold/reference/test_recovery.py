import unittest
import sympy as sp
from recovery import analyze, classify_support, example, corr, coset_reflection, inequivalent, reverse_block, vacancy_twins


def signal(n,s,w):
    x=[0]*n
    for i,a in zip(s,w):
        x[i]=a
    return x


class ReferenceTest(unittest.TestCase):
    def test_prior_examples(self):
        for n,s,w,v,q,a in [
            (10,[0,1,2,5,7],[2,4,6,8,10],[5,4,3,11,7],5,2),
            (8,[0,1,4,5],[2,4,8,12],[5,1,11,9],4,1),
            (15,[0,1,2,5,7,10,12],[3,2,6,9,15,18,21],[7,2,2,13,11,22,17],5,2)]:
            x=signal(n,s,w)
            y=coset_reflection(x,q,a)
            self.assertEqual(y,signal(n,s,v))
            self.assertEqual(corr(x),corr(y))
            self.assertTrue(inequivalent(x,y))
            self.assertFalse(classify_support(n,s,known=True))
            y[0]+=1
            self.assertNotEqual(corr(x),corr(y))

    def test_cross(self):
        s=(0,1,3,4,6,9,10,12,15)
        for field in ('real','complex'):
            self.assertTrue(classify_support(18,s,field,True))
            self.assertFalse(classify_support(18,s,field,False))
            x,y=example(18,s,field)
            self.assertEqual(corr(x),corr(y))
            self.assertTrue(inequivalent(x,y))
            self.assertNotEqual({i for i,a in enumerate(y) if a},set(s))
        x=signal(18,s,[33,1+sp.I,16,4,23,18,2,25,32])
        y=reverse_block(x,3,1,1)
        self.assertEqual(corr(x),corr(y))
        self.assertTrue(inequivalent(x,y))
        larger=[7*j for j in range(6)]+[1,8,22]
        self.assertFalse(classify_support(42,larger))
        x,y=example(42,larger)
        self.assertEqual(corr(x),corr(y))

    def test_vacancy_and_topology(self):
        for q in (6,7,11):
            x,y=vacancy_twins(q)
            self.assertEqual(corr(x),corr(y))
            self.assertTrue(inequivalent(x,y))
            self.assertEqual(sum(bool(a) for a in x),8)
        s=[0,1,3]
        self.assertTrue(classify_support(6,s,'complex',True))
        self.assertFalse(classify_support(6,s,'complex-holomorphic',True))
        x,y=example(6,s,'complex-holomorphic',True)
        self.assertEqual(corr(x),corr(y))
        self.assertTrue(inequivalent(x,y))

    def test_decisions(self):
        ruler=[0,1,2,8,24,72,216]
        for field in ('real','complex'):
            self.assertTrue(classify_support(509,ruler,field))
            self.assertTrue(classify_support(37,[0,1,2,4],field))
            self.assertFalse(classify_support(28,[0,7,14,21,1,8],field,True))
            x,y=example(28,[0,7,14,21,1,8],field,True)
            self.assertEqual(corr(x),corr(y))
            self.assertTrue(inequivalent(x,y))
        self.assertTrue(classify_support(17,[0,1,4,6],'complex'))
        self.assertTrue(classify_support(1031,[1,2,4,8,16,32,64,128,256],'complex'))
        self.assertTrue(classify_support(2,[0,1],'real'))
        self.assertFalse(classify_support(2,[0,1],'complex'))
        for n,s in [(2,[0,1]),(12,[0,1,3,6,7,9]),(16,[0,1,2,4,8,9,10,12]),
                    (15,[0,1,2,5,7,10,12]),(7,[0,1,2,3]),(10,list(range(8)))]:
            for field in ('real','complex'):
                if classify_support(n,s,field,True) is False:
                    x,y=example(n,s,field,True)
                    self.assertEqual(corr(x),corr(y))
                    self.assertTrue(inequivalent(x,y))
                    self.assertEqual({i for i,a in enumerate(y) if a},set(s))
        for n,s in [(0,[]),(6,[1,1]),(8,[-1]),(4,[4])]:
            with self.assertRaises(ValueError):
                classify_support(n,s)
        with self.assertRaises(ValueError):
            example(8,[0,1,2,4])
        self.assertEqual(analyze(8,[0,1,2,4]),(True,None))
        decision,pair=analyze(18,[0,1,3,4,6,9,10,12,15])
        self.assertFalse(decision)
        self.assertTrue(inequivalent(*pair))
        s=(0,1,2,4,5,9,12,13,16,17,21)
        from recovery import compressed_slice, slice_witness
        W=compressed_slice(24,s)
        self.assertEqual(W.cols,3)
        x,y=slice_witness(24,s,W)
        self.assertEqual(corr(x),corr(y))
        self.assertTrue(inequivalent(x,y))

    def test_literal_charts(self):
        from literal import CHARTS, certify, motions
        for (n,s),(t,*_) in CHARTS.items():
            self.assertTrue(certify(n,s,t))
            for known in (True,False):
                # Include relabelling outside the representative and a conjugate reflection.
                sites=sorted((5*i+2)%n for i in s)
                decision,pair=analyze(n,sites,'complex-holomorphic',known)
                self.assertEqual(decision,known and not any(motions(n,s,t)))
                if pair is None:
                    continue
                x,y=pair
                self.assertEqual(corr(x),corr(y))
                self.assertTrue(inequivalent(x,y))
                self.assertEqual([i for i,w in enumerate(x) if w],sites)
                if known:
                    self.assertEqual([i for i,w in enumerate(y) if w],sites)
        for n,s,known in [(32,(1,5,9,17),True),(27,(1,4,10,13),False),
                          (38,(0,1,19),True)]:
            verdict,pair=analyze(n,s,'complex-holomorphic',known)
            self.assertFalse(verdict)
            self.assertEqual(corr(pair[0]),corr(pair[1]))
            self.assertTrue(inequivalent(*pair))
        self.assertTrue(classify_support(27,(1,4,10,13),'complex-holomorphic',True))

    def test_identical_difference_multisets(self):
        from collections import Counter
        from itertools import combinations
        s=(0,1,2,5,8,10)
        t=(0,1,3,4,9,11)
        def differences(sites):
            return Counter(min(b-a,16-b+a) for a,b in combinations(sites,2))
        self.assertEqual(differences(s),differences(t))
        self.assertTrue(classify_support(16,t))
        verdict,pair=analyze(16,s,known=True)
        self.assertFalse(verdict)
        self.assertEqual(corr(pair[0]),corr(pair[1]))
        self.assertTrue(inequivalent(*pair))

if __name__=='__main__':
    unittest.main()
