import sys,time,json,math,argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import numpy as np
from ring_exact import RingExact
# Reproduce author's Poisson / log-linear interpolation and compare dense q.
parser=argparse.ArgumentParser()
parser.add_argument('--nmax', type=int, nargs='+', default=[2,3], help='4+ may require substantial memory')
args=parser.parse_args()
for n in args.nmax:
    t=time.time(); X=RingExact(1019,6,5,12,nmax=n,shared=True)
    print(json.dumps({'kind':'built','nmax':n,'states':X.S,'seconds':time.time()-t}),flush=True)
    qs=[1,2,3,4,6,8,12,16,24,32,48,64,96,128,160,192,256,320,400]
    values={q:X.coverage(q,{9})[9] for q in qs}
    pm=np.array([math.exp(-8+q*math.log(8)-math.lgamma(q+1)) for q in range(1,401)])
    bits=-math.log2(float((pm*2.0**np.interp(np.arange(1,401),qs,np.log2(list(values.values())))).sum()))
    # Dense q 1..80; omitted Poisson tail bounded by mass times C(q)<=1.
    dense={q:values.get(q) or X.coverage(q,{9})[9] for q in range(1,81)}
    mass=math.exp(-8+81*math.log(8)-math.lgamma(82))/(1-8/82) # geometric upper bound on entire tail
    prob=sum(pm[q-1]*v for q,v in dense.items())
    print(json.dumps({'kind':'production_1x','nmax':n,'interp_bits':bits,'dense_bits_upper':-math.log2(prob),'dense_bits_lower':-math.log2(prob+mass),'tail_upper_bound_q_gt_80':mass,'q_bits':{q:-math.log2(v) for q,v in values.items()},'seconds':time.time()-t}),flush=True)
