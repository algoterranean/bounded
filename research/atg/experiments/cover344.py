"""Finite controls of D344 candidate/compatibility masks, using actual native traces."""
from pathlib import Path
import sys
from itertools import product
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, parse, V, run, table

def monitor(F,p,A,R):
    k=len(A); full=(1<<k)-1
    done=full; clause=0; compatible=full
    stage='out'; sign=0; j=m=0
    if len(F)>R or len(F)%3 or len(p)>R: return []
    for jbit,b in enumerate(p):
        compatible &= sum(1<<i for i,a in enumerate(A) if a[jbit]==b)
    for o in range(0,len(F),3):
        tok=int(F[o:o+3],2)
        if stage=='out':
            if tok!=0:return []
            stage='clause'
        elif stage=='clause':
            if tok==1:
                done &= clause
                clause=0
                stage='out'
            elif tok in (2,3):
                sign=tok; j=0; stage='lit'
            else:return []
        else:
            if tok==4:
                j+=1
                if j>R:return []
            elif tok==5 and j:
                m=max(m,j)
                clause |= sum(1<<i for i,a in enumerate(A) if (a[j-1]=='1')==(sign==2))
                stage='clause'
            else:return []
    if stage!='out' or len(p)>m:return []
    return [a[:m] for i,a in enumerate(A) if (done&compatible)>>i&1]

rng=Random(344)
R=128
def machine(p):
    q=max(1,len(p))
    return table(q,lambda s,i,a,b:(s+1,a,b,2,1,1,int(p[s])+1 if p else 0))
checks=0
for _ in range(600):
    F=cnf([[rng.choice((-1,1))*rng.randrange(1,5) for j in range(rng.randrange(4))] for i in range(rng.randrange(5))])
    if len(F)>R:continue
    _,m=parse(F)
    A=[''.join(rng.choice('01') for j in range(R)) for i in range(rng.randrange(1,8))]
    p=''.join(rng.choice('01') for j in range(rng.randrange(5)))
    ok,emitted,steps=run(machine(p),F)
    assert ok and emitted==p
    early=p[:len(F)+1]
    got=monitor(F,early,A,R)
    assert got==[a[:m] for a in A if V(F,a[:m]) and a[:m].startswith(early)]
    assert all(V(F,a) and len(F)+2+len(a)-len(early)<=(len(F)+2)**2 for a in got)
    assert monitor(F+'1',p,A,R)==[]
    checks+=1
# Exponentially many raw failures on a single witness prefix.
rej=table(1,lambda s,i,a,b:(2,a,b,1,1,1,0))
many=0
for x in product((0,1),repeat=5):
    F=''.join(cnf([[1,-1] if bit else [-1,1]]) for bit in x)
    assert len(F)<=R and run(rej,F)==(False,'',1)
    assert monitor(F,'',['0'*R],R)==['0']
    many+=1
# Distinct unit sign patterns require distinct candidate prefixes.
for b in range(1,5):
    cube=[]
    for z in product('01',repeat=b):
        z=''.join(z); F=cnf([[j if bit=='1' else -j] for j,bit in enumerate(z,1)])
        assert sum(V(F,''.join(a)) for a in product('01',repeat=b))==1
        cube.append(z)
    assert len(set(cube))==2**b
print(f'D344 mask checks {checks}, covered distinct tautology raws {many}, unique cube sizes 2,4,8,16')
