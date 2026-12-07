import unittest,sys,random,math
from pathlib import Path
from itertools import combinations_with_replacement
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from ring import Ring
from ring_exact import RingExact
from independent import Oracle

class Validation(unittest.TestCase):
    def test_oracle_invariants_and_parity(self):
        rng=random.Random(47)
        for p in [(3,3,1,2,1),(5,5,2,3,2),(11,5,1,2,1)]:
            o=Oracle(*p); r=Ring(*p,shared=True)
            self.assertEqual(len(o.masks),r.total)
            self.assertEqual(o.covered([]),0)
            for _ in range(20):
                a,b=[o.signatures[rng.randrange(r.total)] for i in range(2)]
                self.assertGreaterEqual(o.covered([a]),1)
                self.assertEqual(o.covered([a,a]),o.covered([a]))
                self.assertGreaterEqual(o.covered([a,b]),o.covered([a]))
                self.assertEqual(o.covered([a,b]),r.covered([a,b]))
    def test_exact_q2_underestimate_not_due_to_nmax(self):
        p=(19,1,2,2,2); o=Oracle(*p); r=Ring(*p,shared=True); total=0
        for i,j in combinations_with_replacement(range(r.total),2):
            sigs=[o.signatures[i],o.signatures[j]]
            n=o.covered(sigs)
            self.assertEqual(n,r.covered(sigs))
            total+=(1 if i==j else 2)*n
        self.assertEqual((total,r.total**3),(31426,1481544))
        model=[RingExact(19,2,2,2,nmax=n,shared=True).coverage(2,{1})[1] for n in (2,3,4)]
        self.assertGreater(total/r.total**3,model[0])
        self.assertTrue(all(math.isclose(v,model[0],rel_tol=1e-12) for v in model))
    def test_exhaustive_single_signature_conservative_direction(self):
        o=Oracle(11,3,1,2,1)
        counts=[o.covered([s]) for s in o.signatures]
        self.assertEqual(sum(counts),352)
        model=RingExact(11,1,2,1,nmax=2,shared=True).coverage(1,{2})[2]
        self.assertGreater(model,sum(counts)/352**2)

if __name__=='__main__': unittest.main()
