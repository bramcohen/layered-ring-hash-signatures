import sys,json,math
from pathlib import Path
from itertools import combinations_with_replacement
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from ring import Ring
from ring_exact import RingExact
from independent import Oracle
for p in [(19,1,2,2,2),(19,2,2,3,2),(19,2,2,3,3)]:
    m,D,c,g,E=p; R=Ring(*p,shared=True); O=Oracle(*p); num=0; checks=0
    for i,j in combinations_with_replacement(range(R.total),2):
        s=[O.signatures[i],O.signatures[j]]
        a,b=O.covered(s),R.covered(s)
        assert a==b,(p,i,j,a,b)
        num+=(1 if i==j else 2)*a; checks+=1
    model=RingExact(m,c,g,E,nmax=2,shared=True).coverage(2,{1})[1]
    actual=num/R.total**3
    print(json.dumps({'params':p,'q':2,'independent_checks':checks,'numerator':num,'denominator':R.total**3,'actual':actual,'model':model,'optimism_bits':math.log2(actual/model)}),flush=True)
