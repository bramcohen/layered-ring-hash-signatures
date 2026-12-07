"""Independent shared-chain forward-closure oracle, NOT a cryptographic implementation.
Construct a dependency DAG from the paper, propagate disclosed values through gates,
then enumerate target revelation sets. No use of upstream counting/closure routines.
"""
from itertools import product
from collections import deque

class Oracle:
    def __init__(self, m, D, c, g, E, offsets=None):
        self.m,self.D,self.c,self.g,self.E=m,D,c,g,E
        self.X=offsets or [pow(pow(2,-1,m),i,m) for i in range(D)]
        self.ids={}; self.rules=[]; self.users=[]
        def ID(v):
            if v not in self.ids:
                self.ids[v]=len(self.ids); self.users.append([])
            return self.ids[v]
        self.ID=ID
        def gate(inputs,out):
            deps=set(ID(x) for x in inputs); dest=ID(out); r=len(self.rules)
            self.rules.append((deps,dest))
            for a in deps: self.users[a].append(r)
        for j in range(m):
            for t in range(c): gate([('s',j,t)],('s',j,t+1))
            gate([('s',j,c)],('v',D,j,0))
        for i in range(D,0,-1):
            for j in range(m):
                for t in range(c): gate([('v',i,j,t)],('v',i,j,t+1))
        for i in range(D):
            for j in range(m):
                gate([('v',i+1,j,c),('v',i+1,(j+self.X[i])%m,c)],('v',i,j,0))
        self.k=(m-1).bit_length()
        for j in range(m): gate([('v',0,j,0)],('t',0,j))
        self.public=[ID(('t',0,j)) for j in range(m,1<<self.k)]
        for l in range(self.k):
            for j in range(1<<(self.k-l-1)):
                gate([('t',l,2*j),('t',l,2*j+1)],('t',l+1,j))
        words=[w for w in product(range(c+1),repeat=g) if sum(w)==E]
        self.signatures=[]; self.masks=[]
        for start,bits,blocks in product(range(m),product((0,1),repeat=D),product(words,repeat=(D+1)//g)):
            deps=sum(blocks,()); path=[start]
            for i,b in enumerate(bits): path.append((path[-1]+b*self.X[i])%m)
            sig=(path,bits,deps); self.signatures.append(sig)
            self.masks.append(sum(1<<x for x in set(self.reveals(sig))))
    def reveals(self,sig):
        path,bits,dep=sig; ID=self.ID
        vals=[ID(('s',path[-1],self.c-dep[-1]))]
        for i,b in enumerate(bits):
            sib=(path[i]+(1-b)*self.X[i])%self.m
            vals.append(ID(('v',i+1,sib,self.c-dep[i])))
        vals += [ID(('t',l,(path[0]>>l)^1)) for l in range(self.k)]
        return vals
    def closure(self,sigs):
        missing=[len(a) for a,b in self.rules]; seen=set(); todo=deque(self.public)
        for s in sigs: todo.extend(self.reveals(s))
        while todo:
            v=todo.popleft()
            if v in seen: continue
            seen.add(v)
            for r in self.users[v]:
                missing[r]-=1
                if missing[r]==0: todo.append(self.rules[r][1])
        return sum(1<<x for x in seen)
    def covered(self,sigs):
        known=self.closure(sigs)
        return sum(mask & known == mask for mask in self.masks)
