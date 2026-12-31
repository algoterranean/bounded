"""Finite adaptive transcript selection with actual historical raw SAT Val.
Advice bank is explicit fixture data, not an EXP implementation or oracle theorem.
"""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
forms=[[],[[]],[[(0,True)]],[[(0,False)]],
       [[(0,True)],[(0,False)]], [[(1,True)],[(0,False),(1,False)]],
       [[(1,True)]], [[(0,True),(1,False)]]]
raw=[tuple(N.encode_formula(f)) for f in forms]
width=[max((i for c in f for i,b in c),default=-1)+1 for f in forms]
valcalls=0
def val(q,w):
    global valcalls
    valcalls+=1
    return len(w)==width[q] and N.raw_verify(raw[q],w)
W=[[w for w in product((0,1),repeat=a) if val(q,w)] for q,a in enumerate(width)]
def state(seed,path):
    # Stop at depth 4, or on a history-sensitive early exit.
    if len(path)==4 or (len(path)>=2 and (seed+sum(path)+len(path))%7==0):
        return None
    return (seed+len(path)+3*sum((i+1)*b for i,b in enumerate(path)))%len(raw)
def output(seed,path):
    return (seed*31+sum((i+2)*b for i,b in enumerate(path)))%256
# Packet wire: 4-bit q, 1 sign, 3-bit witness length, witness bits;
# 8-bit deterministic output. Number of queries is decoded from controller.
def pack(steps,out):
    return tuple(b for q,s,w in steps for b in (*N.bits(q,4),s,*N.bits(len(w),3),*w))+tuple(N.bits(out,8))
def intbits(w):return int(''.join(map(str,w))or '0',2)
def check(seed,p):
    k=0;path=[]
    while (q:=state(seed,path)) is not None:
        if k+8>len(p):return None
        z=intbits(p[k:k+4]);b=p[k+4];a=intbits(p[k+5:k+8]);k+=8
        if z!=q or k+a>len(p):return None
        w=p[k:k+a];k+=a
        if b and not val(q,w):return None
        if not b and a:return None
        path.append(b)
    if k+8!=len(p) or intbits(p[k:])!=output(seed,path):return None
    return tuple(path),output(seed,path)
def make(seed,choices,truthful=False):
    steps=[];path=[]
    while (q:=state(seed,path)) is not None:
        b=bool(W[q]) if truthful else choices[len(path)]
        w=min(W[q]) if b and W[q] else (0,)*width[q] if b else ()
        steps.append((q,int(b),w));path.append(int(b))
    return pack(steps,output(seed,path))
# All bit queries share same advice ordinal; no cross-advice mixing.
queries=candidates=valid=bad=wrong_no=actual=offgood=0
for seed in range(64):
    genuine=make(seed,(),True);expected=check(seed,genuine);assert expected is not None
    bank=[make(seed,c) for c in product((0,1),repeat=4)] + [genuine, genuine[:-1], genuine+(0,)]
    for m in (128,256,512):
        roster=[]
        for adv,p in enumerate(bank):
            # Explicit compact bit interpreter at m, wrong off good lengths.
            def query(mode,j,length=m):
                global queries
                queries+=1
                if length not in (128,256,512):return 0
                return N.bits(len(p),16)[j] if mode==0 else p[j] if j<len(p) else 0
            sz=intbits(tuple(query(0,j)for j in range(16)))
            got=tuple(query(1,j)for j in range(sz));candidates+=1
            v=check(seed,got)
            if v is None:bad+=1;continue
            valid+=1;roster.append(v)
            if v!=expected:
                assert v[0]<expected[0];wrong_no+=1
        assert max(roster)==expected;actual+=1
        assert intbits(tuple(query(0,j,384)for j in range(16)))==0;offgood+=1
print('historical raw adaptive Val checks',valcalls,'compact bit queries',queries)
print('same-advice candidates',candidates,'feasible',valid,'rejected',bad,
      'feasible strictly smaller false-NO paths',wrong_no)
print('exact selected adaptive runs',actual,'off-good corruptions',offgood)
