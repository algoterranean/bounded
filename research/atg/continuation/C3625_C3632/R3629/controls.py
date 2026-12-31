"""Actual historical native trace/clock controls of a toy disjoint NP bit-pair.
The finite lookup machine is not the arbitrary self-specialized proof source.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
perm=[6,1,7,0,4,3,2,5] # toy permutation, no hardness claim
def num(w):return int(''.join(map(str,w))or '0',2)
def key(y,j):return tuple(N.bits(y,3))+tuple(N.bits(j,2))
def decode(k):return (num(k[:3]),num(k[3:])) if len(k)==5 else None
def valid(k,b,w):
    z=decode(k)
    return z is not None and z[1]<3 and len(w)==3 and perm[num(w)]==z[0] and w[z[1]]==b
def label(k):
    z=decode(k)
    return int(N.bits(perm.index(z[0]),3)[z[1]]) if z is not None and z[1]<3 else 0
# Literal deterministic native bit trie, starting at left sentinel.
prefix=[tuple(x)for l in range(5)for x in product((0,1),repeat=l)]
ids={x:i+1 for i,x in enumerate(prefix)};q=1+len(prefix)
rows=[]
for s in range(q):
    for a in range(4):
        move=1
        if s==0:dest=ids[()];move=2
        elif a not in (1,2):dest=q+1
        else:
            k=prefix[s-1]+(a-1,)
            if len(k)==5:dest=q if label(k) else q+1
            else:dest=ids[k];move=2
        for w in product(range(3),repeat=5):rows.append(N.Row(dest,w+(move,1,1,1,1,1)))
rows=tuple(rows);E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
# Statically enumerate all toy witnesses to check disjointness.
checks=0
for k in product((0,1),repeat=5):
    labels={b for b in (0,1)for w in product((0,1),repeat=3)if valid(k,b,w)}
    checks+=16;assert len(labels)<=1

def receipt(k,d,b):
    M=N.Machine(k,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    sn=[P.snap(M)]
    while M.s<q:M.step();sn.append(P.snap(M))
    t=M.t;Z=P.pack(E,k,sn);C=P.pack_clock(len(k),t,d)
    assert P.check_trace(E,P.mark(k),t,Z,bool(b),(q,rows))
    assert P.check_clock(len(k),t,d,C)
    assert not P.check_trace(E,P.mark(k),t,Z,not bool(b),(q,rows))
    return t,bytes(Z),bytes(C)
passed=dummy=repeat=change=paid=trace=0
for d in (1,2,5,9):
    prior={};last=0
    for i in range(24):
        # Adapt to prior physical record checksum, histories are not erased.
        y=(i+last)%8;j=(i//8)%3;k=key(y,j);w=tuple(N.bits(perm.index(y),3));b=w[j]
        for x,c,a in ((k,1-b,w),(k,b,w),(k,b,w)):
            if not valid(x,c,a):
                dummy+=1;continue # invalid challenge requires no actual trace
            fresh=receipt(x,d,c)
            if x in prior:
                assert prior[x]==fresh;repeat+=1
            else:prior[x]=fresh
            passed+=1;paid+=len(fresh[2]);trace+=len(fresh[1])
            new=sum(fresh[1])+sum(fresh[2]);change+=new!=last;last=new
    assert not valid(key(0,3),0,(0,0,0))
print('toy pair verifier calls',checks,'physical native code bits',len(E),'states',q)
print('actual signed trace and clock',passed,'invalid witness dummies',dummy,'identical repeated records',repeat,'history changes',change)
print('paid clock bits',paid,'paid trace bits',trace,'opposite-sign rejects',passed)
