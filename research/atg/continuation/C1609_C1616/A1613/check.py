from itertools import product
from random import Random
rng=Random(1613)
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def val(f,w):return all(any(w[j]==p for j,p in cl)for cl in f)
def word(x):return (1,)*len(x)+(0,)+tuple(x)
def read(z,i):
    j=i
    while z[j]:j+=1
    n=j-i;j+=1
    return tuple(z[j:j+n]),j+n
def seq(xs):return word(tuple(b for x in xs for b in word(x)))
def readseq(z,i):
    payload,j=read(z,i);out=[];k=0
    while k<len(payload):
        x,k=read(payload,k);out.append(x)
    return out,j
checks=pos=neg=padded=0
for trial in range(120):
    elems=[tuple(rng.randrange(2)for _ in range(rng.randrange(8)))for _ in range(rng.randrange(7))]
    fs=[[]]+[[[(rng.randrange(3),rng.randrange(2))for _ in range(rng.randrange(4))]for _ in range(rng.randrange(6))]for _ in range(rng.randrange(1,7))]
    entries=[]
    for f in fs:
        S=[w for w in product((0,1),repeat=3)if val(f,w)]
        entries.append((raw(f),int(bool(S)),S[0]if S else ()))
    payload=seq(elems)+seq([word(F)+(b,)+word(w) for F,b,w in entries])
    old,i=readseq(payload,0);lib,j=readseq(payload,i)
    assert j==len(payload) and old==elems
    parsed=[]
    for ent,(F,b,w),f in zip(lib,entries,fs):
        k,e=read(ent,0);v=ent[e];u,end=read(ent,e+1)
        assert end==len(ent) and (k,v,u)==(F,b,w)
        assert v==int(any(val(f,a)for a in product((0,1),repeat=3)))
        if v:assert val(f,u);pos+=1
        else:neg+=1
        parsed.append(k)
        checks+=1
    # Padded tautology/contradiction exceed *whole* payload, no raw table entry.
    G=raw([[(0,0),(0,1)]]*(len(payload)+1))
    Bad=raw([[]]+[[(0,0),(0,1)]]*(len(payload)+1))
    assert len(G)>len(payload) and len(Bad)>len(payload)
    assert G not in parsed and Bad not in parsed
    padded+=2
print('entry projection/truth checks',checks,'positive',pos,'negative',neg,'padded nonentries',padded)
