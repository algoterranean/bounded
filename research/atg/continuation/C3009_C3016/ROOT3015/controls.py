"""Actual native finite-window dummy collection and stage greedy controls."""
from itertools import product
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Literal trie compiler inherited from R2913; actual native dense table.
def trie(words):
    prefixes=[()]
    for w in words:
        for i in range(1,len(w)+1):
            if w[:i] not in prefixes:prefixes.append(w[:i])
    q=1+len(prefixes);rows=[]
    lookup={p:i+1 for i,p in enumerate(prefixes)}
    for z in range(q):
        for a in range(4):
            if z==0:d=lookup[()] if a==0 else q+1
            else:
                p=prefixes[z-1]
                d=q if a==3 and p in words else lookup.get(p+(a-1,),q+1) if a in (1,2) else q+1
            rows.extend([N.Row(d,(0,)*5+(2,)+(1,)*5)]*243)
    return N.serialize(rows,q,5)
bases=[[( (0,True), )], [((0,False),)], [((0,True),),((0,False),)]]
def raw(A,p=()):
    return tuple(N.encode_formula(A+[[(i,b)] for i,b in enumerate(p)]))
forms={raw(A,p) for A in bases for p in ((),(False,),(True,))}
ws=[(False,),(True,)]
positive={F:next((w for w in ws if N.raw_verify(F,w)),None) for F in forms}
E=trie(sorted(F for F,w in positive.items() if w is not None)); q,rows=N.parse(E,5)
parsed=(q,rows); stage=max(map(len,forms)); d=2
def run(F,T):
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    for _ in range(T):
        if M.s>=q:break
        M.step();H.append(Q.snap(M))
    return None if M.s<q else M.s==q,H
elapsed={}
for F,w in positive.items():
    sign,H=run(F,(len(F)+2)**d)
    assert sign==(w is not None)
    t=len(H)-1
    packet=Q.build(E,F,H,d,w if sign else None)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(()),packet,parsed)
    elapsed[F]=t
B=max(elapsed.values())
def clipped(B,m,d):
    a=min(B,1)
    for _ in range(d):
        a=min(B,a*(m+2))
        if a==B:break
    return a
T=clipped(B,stage,d)
assert T==min(B,(stage+2)**d)==B
checks=0
for F,w in positive.items():
    sign,H=run(F,T)
    assert sign==(w is not None) and len(H)-1==elapsed[F]
    for submitted in [(),*ws]:
        packet=Q.build(E,F,H,d,w if sign else None)
        ok=Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(submitted),packet,parsed)
        assert ok==(sign or not N.raw_verify(F,submitted))
        checks+=1
for A in bases:
    F=raw(A)
    if positive[F] is None:continue
    answer=next(b for b in (False,True) if run(raw(A,(b,)),T)[0] is True)
    assert N.raw_verify(F,(answer,))
# The actual maximal-elapsed query loses under one-less cap.
Fmax=max(elapsed,key=elapsed.get)
assert run(Fmax,T-1)[0] is None
arithmetic=0
for b,m,e in product(range(1,64), range(10),range(1,9)):
    assert clipped(b,m,e)==min(b,(m+2)**e)
    arithmetic+=1
print('actual native forms',len(forms),'max elapsed',B,'literal code bits',len(E))
print('dummy packets',len(forms),'all challenge checks',checks,'greedy successful positive bases',sum(positive[raw(A)] is not None for A in bases),'clipped arithmetic',arithmetic)
