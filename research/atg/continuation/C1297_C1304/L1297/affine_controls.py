"""Finite test: arbitrary prefix-dependent affine blocks over F2.
Tests exact path coverage, branching budget, and verifier selection.
This is not an implementation of the old native trace checker or PV witnessing.
"""
import random
from itertools import product

def affine(A,b,n):
    rows=[list(row)+[rhs] for row,rhs in zip(A,b)]
    piv=[]
    for c in range(n):
        k=next((k for k in range(len(piv),len(rows)) if rows[k][c]),None)
        if k is None: continue
        j=len(piv)
        rows[j],rows[k]=rows[k],rows[j]
        for i,row in enumerate(rows):
            if i!=j and row[c]: rows[i]=[x^y for x,y in zip(row,rows[j])]
        piv.append(c)
    if any(not any(row[:n]) and row[n] for row in rows): return None
    free=[c for c in range(n) if c not in piv]
    def outputs():
        for bits in product((0,1),repeat=len(free)):
            y=[0]*n
            for c,v in zip(free,bits): y[c]=v
            for row,p in zip(rows,piv): y[p]=row[n]^ (sum(row[c]*y[c] for c in free)%2)
            yield tuple(y)
    return len(free),outputs

def recover(blocks,widths,B):
    level=[((),0)]
    for j,n in enumerate(widths):
        nxt=[]
        for prefix,used in level:
            A,b=blocks[j][prefix]
            out=affine(A,b,n)
            if out is None: continue
            t,outputs=out
            if used+t<=B:
                nxt.extend((prefix+y,used+t) for y in outputs())
        assert len(nxt)<=2**B
        assert sum(2**(B-used) for _,used in nxt)<=2**B
        level=nxt
    return set(level)

def truth(blocks,widths,B):
    n=sum(widths)
    ans=set()
    for y in product((0,1),repeat=n):
        start=used=0
        for j,w in enumerate(widths):
            A,b=blocks[j][y[:start]]
            if not all(sum(a*x for a,x in zip(row,y[start:start+w]))%2==rhs for row,rhs in zip(A,b)): break
            count=sum(all(sum(a*x for a,x in zip(row,v))%2==rhs for row,rhs in zip(A,b)) for v in product((0,1),repeat=w))
            used+=count.bit_length()-1
            start+=w
        else:
            if used<=B: ans.add((y,used))
    return ans

rng=random.Random(1297)
runs=0
for _ in range(250):
    widths=[rng.randrange(1,4) for _ in range(rng.randrange(1,4))]
    blocks=[]; before=0
    for n in widths:
        block={}
        for p in product((0,1),repeat=before):
            rows=rng.randrange(n+2)
            A=tuple(tuple(rng.randrange(2) for _ in range(n)) for _ in range(rows))
            b=tuple(rng.randrange(2) for _ in range(rows))
            block[p]=(A,b)
        blocks.append(block); before+=n
    for B in range(before+1):
        assert recover(blocks,widths,B)==truth(blocks,widths,B)
        runs+=1
print(f"{runs} prefix-dependent affine path-budget checks passed.")
