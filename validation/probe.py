import sys,random,json,time,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from ring import Ring
from ring_exact import RingExact
from independent import Oracle
rng=random.Random(20261207)
start=time.time()
# Independent implementation parity; includes shared-node wrap-around, padding,
# duplicate histories, and q beyond truncation (not a security estimate).
checks=0
for p in [(3,3,1,2,1),(5,5,1,2,1),(11,5,1,2,1),(19,3,2,2,2),(5,7,1,2,1)]:
    O=Oracle(*p); R=Ring(*p,shared=True)
    for q in (0,1,2,3,4,8):
        for _ in range(12):
            sigs=[O.signatures[rng.randrange(len(O.signatures))] for _ in range(q)]
            a,b=O.covered(sigs),R.covered(sigs)
            assert a==b,(p,q,a,b)
            checks+=1
    print(json.dumps({'kind':'oracle_parity','params':p,'targets':R.total,'checks':72}),flush=True)
print(json.dumps({'kind':'oracle_total','checks':checks,'seconds':time.time()-start}),flush=True)
# Exhaustive q=1 expectation, no sampling uncertainty. q/m <= .15.
for m,D in [(11,3),(11,5),(19,3),(19,5),(29,3),(29,5)]:
    p=(m,D,1,2,1); O=Oracle(*p); R=Ring(*p,shared=True)
    counts=[R.covered([s]) for s in O.signatures]
    actual=sum(counts)/R.total**2
    model=RingExact(m,1,2,1,nmax=3,shared=True).coverage(1,{(D+1)//2})[(D+1)//2]
    print(json.dumps({'kind':'exhaustive_q1','params':p,'histories':len(counts),'covered_sum':sum(counts),'total':R.total,'actual':actual,'model':model,'optimism_bits':math.log2(actual/model),'max_count':max(counts)}),flush=True)
# MC diagnostic, never represented as a full-size proof. Fixed independent seeds,
# sample dispersion and top-1% contribution recorded. Valid q/m only.
for m in (11,29,101):
    for D in (5,11,23):
        R=Ring(m,D,1,2,1,shared=True)
        for q in (1, min(4,int(.15*m))):
            if q==1 and m==11: continue
            vals=[]
            for seed in (71,149):
                rr=random.Random(seed); vals.append([R.covered([R.sample(rr) for _ in range(q)]) for __ in range(2000)])
            flat=sum(vals,[]); actual=sum(flat)/len(flat)/R.total
            models={n:RingExact(m,1,2,1,nmax=n,shared=True).coverage(q,{(D+1)//2})[(D+1)//2] for n in (2,3,4)}
            print(json.dumps({'kind':'sample','params':[m,D,1,2,1],'q':q,'n':len(flat),'mean_count':sum(flat)/len(flat),'halves':[sum(v)/len(v) for v in vals],'max_count':max(flat),'top1_share':sum(sorted(flat)[-40:])/sum(flat),'actual':actual,'model':models,'optimism_bits':{n:math.log2(actual/v) for n,v in models.items()}}),flush=True)
