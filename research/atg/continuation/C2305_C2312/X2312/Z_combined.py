from itertools import combinations,product
from math import prod
from pathlib import Path
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A2309'))
from periodic import Q,enc
rng=random.Random(2312)
b=4
# For already normal-form clause sets, include exact highest-variable width
# marker if any chosen raw variable width is missing. Literal Val remains actual.
features=[(l,idx) for l in range(1,b+1) for d in range(4) for idx in combinations(range(l),d)]
seeds=[s for l in range(1,b+1) for s in product((0,1),repeat=l)]
checks=0
for m in (1,3,9,16,25):
    for j in range(8):
        C={tuple(sorted(set((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(0,4))))) for _ in range(5)}
        C=[cl for cl in C if not any((i,1-v) in cl for i,v in cl)]
        F=enc(C+[((m-1,0),(m-1,1))])
        u=[]
        for l in range(1,b+1):
            cf={}
            for cl in C:
                p={():1}
                for i,v in cl:
                    f={(i%l,):1} if v==0 else {():1,(i%l,):-1}
                    pp={}
                    for k,x in p.items():
                        for h,y in f.items():
                            key=tuple(sorted(set(k+h)));pp[key]=pp.get(key,0)+x*y
                    p=pp
                for k,x in p.items():cf[k]=cf.get(k,0)+x
            u.extend(cf.get(k,0) for L,k in features if L==l)
        for seed in seeds:
            v=[prod(seed[i] for i in k) if l==len(seed) else 0 for l,k in features]
            z=tuple(seed[i%len(seed)] for i in range(m))
            c=sum(not any(z[i]==a for i,a in cl) for cl in C)
            assert c==sum(x*y for x,y in zip(u,v))
            assert (c==0)==Q.val(F,Q.mark(z));checks+=1
print('combined residue-block rank width',len(features),'crossed actual Val checks',checks,'maximum row width',25)
