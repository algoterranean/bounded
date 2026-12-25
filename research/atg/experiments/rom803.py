#!/usr/bin/env python3
"""Actual native 36-row finite-ROM address scan/rewind controls."""
import sys
import random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"baseline"/"Track_A"))
from checks import table, read_table

rng=random.Random(803)
calls=updates=rows=0
for L in (1,2,3,4,7,8,15,16,31,32,63,64,127,128,255):
    advice=[rng.randrange(2) for _ in range(L)]
    words={format(j+1,"b"):advice[j] for j in range(L)}
    prefixes={""}
    for w in words:
        prefixes.update(w[:i] for i in range(1,len(w)+1))
    assert len(prefixes)<=4*(L+1)
    depth=max(map(len,words))
    labels=[("trie",p) for p in sorted(prefixes,key=lambda s:(len(s),s))]
    labels += [("rewind",b,r) for b in (0,1) for r in range(1,depth+1)]
    labels += [("return",b) for b in (0,1)]
    idx={x:i for i,x in enumerate(labels)}
    q=len(labels)
    assert idx[("trie","")]==0
    def transition(s,i,a,b):
        lab=labels[s]
        if lab[0]=="trie":
            p=lab[1]
            if a in (1,2) and p+str(a-1) in prefixes:
                return idx[("trie",p+str(a-1))],a,b,1,2,1,0
            if a==0 and p in words:
                return idx[("rewind",words[p],len(p))],a,b,1,1,1,0
            return q+1,a,b,1,1,1,0
        if lab[0]=="rewind":
            _,bit,r=lab
            nxt=("return",bit) if r==1 else ("rewind",bit,r-1)
            return idx[nxt],a,b,1,0,1,0
        return q+1,a,b,1,1,1,0
    e=table(q,transition)
    parsed=read_table(e)
    assert parsed is not None
    _,rules=parsed
    rows+=36*q
    for address,bit in words.items():
        for _ in range(4):
            start=rng.randrange(0,12)
            A={j:rng.randrange(3) for j in range(start+len(address)+5)}
            for j,c in enumerate(address,start): A[j]=int(c)+1
            A[start+len(address)]=0
            B={j:rng.randrange(3) for j in range(9)}
            staple=A.copy(),B.copy()
            F="01011"
            inp=[0]+[int(c)+1 for c in F]+[3]
            i=rng.randrange(len(inp)); k=rng.randrange(0,9); j=start
            oldi=i; oldk=k; s=0; steps=0
            while labels[s][0]!="return":
                row=((s*4+inp[i])*3+A.get(j,0))*3+B.get(k,0)
                s,A[j],B[k],di,dj,dk,x=rules[row]
                assert s<q and x==0
                i=min(len(inp)-1,max(0,i+di-1))
                j=max(0,j+dj-1); k=max(0,k+dk-1)
                steps+=1
            assert labels[s]==("return",bit)
            assert (i,j,k)==(oldi,start,oldk) and (A,B)==staple
            assert steps==2*len(address)+1
            calls+=1; updates+=steps
print(f"rom803 PASS: {rows:,} actual 36-row entries; {calls:,} advice accesses; {updates:,} genuine steps, exact restoration")
