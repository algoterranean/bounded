#!/usr/bin/env python3
"""Finite controls of modular slice isolation and adaptive unary headers."""
from itertools import product
from pathlib import Path
import random,sys,math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(882)
def prime(n): return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
isolations=checks=0
for _ in range(180):
    names=sorted(rng.sample(range(1,20),rng.randrange(1,8)))
    clauses=[[i,-i] for i in names]
    clauses += [[rng.choice(names)*rng.choice([-1,1]) for _ in range(rng.randrange(1,5))]
                for _ in range(rng.randrange(0,7))]
    F=cnf(clauses);_,width=parse(F)
    def dense(z):
        out=['0']*width
        for i,b in zip(names,f'{z:0{len(names)}b}'):out[i-1]=b
        return ''.join(out)
    S=[z for z in range(2**len(names)) if V(F,dense(z))]
    # Short coordinate pins define a genuine slice.
    pins={j:rng.randrange(2) for j in rng.sample(range(len(names)),rng.randrange(0,min(3,len(names))+1))}
    S=[z for z in S if all(int(f'{z:0{len(names)}b}'[j])==b for j,b in pins.items())]
    if not S:continue
    for target in rng.sample(S,min(4,len(S))):
        H=len(names)*(len(S)-1)
        p=next(p for p in range(2,8*(H+1)**2+1) if prime(p) and all(
            (z-target)%p for z in S if z!=target))
        residue=target%p
        assert [z for z in S if z%p==residue]==[target]
        # Bitwise answers to the existential bit queries reconstruct word.
        bits=[int(any(z%p==residue and ((z>>j)&1) for z in S)) for j in range(len(names))]
        word=sum(b<<j for j,b in enumerate(bits))
        assert word==target and V(F,dense(word))
        isolations+=1;checks+=len(names)
def encode(k,B):
    kb=bin(k)[2:];head='1'+'1'*len(kb)+'0'+kb
    length=(B**3-1).bit_length()
    assert len(head)<=length
    return int(head+'0'*(length-len(head)),2)
def decode(M):
    s=bin(M)[2:];end=s.index('0',1);b=end-1
    kb=s[end+1:end+1+b];tail=s[end+1+b:]
    assert b>=1 and len(kb)==b and kb[0]=='1' and not set(tail)-{'0'}
    return int(kb,2)
pads=0
for k in range(4,1024):
    for t in (k+2,k*k+1,k**3+17,2**(k.bit_length()+6)):
        B=t+k+2;M=encode(k,B)
        assert decode(M)==k and B*B<=M<=B**4 and t<=M
        pads+=1
print(f'isolate882 PASS: {isolations} genuine modular slice isolations; {checks} bit-query reconstructions; {pads} adaptive near-scale header decodes')
