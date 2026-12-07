import sys,json,math,time
from pathlib import Path
from itertools import combinations_with_replacement
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from ring import Ring
from ring_exact import RingExact
from independent import Oracle
for m,D,q,independent in [(19,1,2,True),(19,3,2,False),(29,1,3,False)]:
    p=(m,D,1,2,1); R=Ring(*p,shared=True); O=Oracle(*p)
    N=R.total; covered_sum=0; weight_sum=0; checks=0; t=time.time()
    for ids in combinations_with_replacement(range(N),q):
        weight=math.factorial(q)
        for j in set(ids): weight//=math.factorial(ids.count(j))
        sigs=[O.signatures[i] for i in ids]
        count=R.covered(sigs)
        if independent: assert count==O.covered(sigs)
        covered_sum+=weight*count; weight_sum+=weight; checks+=1
    assert weight_sum==N**q
    actual=covered_sum/N**(q+1)
    models={n:RingExact(m,1,2,1,nmax=n,shared=True).coverage(q,{(D+1)//2})[(D+1)//2] for n in (2,3,4)}
    print(json.dumps({'kind':'exhaustive_multi','params':p,'q':q,'unordered_histories':checks,'ordered_histories':weight_sum,'independent_oracle':independent,'covered_sum':covered_sum,'denominator':N**(q+1),'actual':actual,'model':models,'optimism_bits':{n:math.log2(actual/v) for n,v in models.items()},'seconds':time.time()-t}),flush=True)
