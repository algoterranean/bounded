"""Fixed-block AC0-style binary sparse CNF to exact historical marked unary CNF."""
from pathlib import Path
from itertools import product
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
# Fixed three-bit tokens: 0 open,1 close,2 positive,3 negative,
# 4 bit0,5 bit1,6 end-ID. IDs canonical positive binary, no leading zero.
def pack(ts):return Q.mark([b for t in ts for b in N.bits(t,3)])
def toks(F):
    raw=Q.unmark(F)
    if raw is None or len(raw)%3:return None
    return [4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
def parse(F):
    ts=toks(F)
    if ts is None:return None
    groups=[];i=0
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            p=i
            if ts[i] not in (2,3):return None
            s=ts[i]==2;i+=1;k=i
            if i>=len(ts) or ts[i]!=5:return None
            while i<len(ts) and ts[i] in (4,5):i+=1
            if i>=len(ts) or ts[i]!=6:return None
            c.append((p,tuple(v-4 for v in ts[k:i]),s));i+=1
        if i>=len(ts):return None
        groups.append((i,c));i+=1
    return ts,groups
def binary_cnf(groups):
    ts=[]
    for c in groups:
        ts.append(0)
        for id,s in c:
            ts.extend([2 if s else 3]+[4+v for v in id]+[6])
        ts.append(1)
    return pack(ts)

def bin_val(F,w):
    p=parse(F);a=Q.unmark(w)
    if p is None or a is None:return False
    ts,groups=p
    if len(a)!=len(ts):return False
    occ={i:(ID,s) for _,c in groups for i,ID,s in c}
    if any(a[i] for i in range(len(ts)) if i not in occ):return False
    val={}
    for i,(ID,s) in occ.items():
        if ID in val and val[ID]!=a[i]:return False
        val[ID]=a[i]
    return all(any(bool(a[i])==s for i,ID,s in c) for _,c in groups)
def raw_tokens(C):
    return [v for c in C for v in [0]+[x for i,p in c for x in [2 if p else 3]+[4]*(i+1)+[5]]+[1]]
TA=raw_tokens([[(0,1),(0,0)]])
TB=raw_tokens([[(0,1),(0,0),(0,1)]])
assert len(TA)==8 and len(TB)==11
# Every residual r>=77 supports r=8a+11b by choose b<8.
def pad(r):
    b=next(b for b in range(8) if (r-11*b)%8==0);a=(r-11*b)//8
    assert a>=0
    return TA*a+TB*b
def transform(F):
    p=parse(F)
    if p is None:return pack([0,1])
    ts,groups=p;n=len(ts);blocks=[[] for _ in range(n+1)];seen={}
    for close,c in groups:
        prev=None
        for i,ID,s in c:
            first=seen.setdefault(ID,i);lit=(first+1,s);z=n+i+1
            if prev is None:
                C=[[(lit[0],not s),(z,1)],[lit,(z,0)]]
            else:
                C=[[(lit[0],not s),(z,1)],[(prev,0),(z,1)],[lit,(prev,1),(z,0)]]
            blocks[i]=C;prev=z
        blocks[close]=[[]] if prev is None else [[(prev,1)]]
    blocks[n]=[[(2*n+1,1),(2*n+1,0)]]
    B=32*(n+2)+96
    out=[]
    for C in blocks:
        t=raw_tokens(C);r=B-len(t);assert r>=77
        out.extend(t+pad(r))
    assert len(out)==(n+1)*B
    return pack(out)
def forward(F,w):
    p=parse(F);a=Q.unmark(w)
    if p is None or a is None or not bin_val(F,w):return bytearray()
    ts,groups=p;n=len(ts);x=[0]*(2*n+2);seen={}
    for _,c in groups:
        pref=False
        for i,ID,s in c:
            j=seen.setdefault(ID,i);x[j+1]=a[i]
            pref=pref or bool(a[i])==s;x[n+i+1]=int(pref)
    return Q.mark(x)
def backward(F,w):
    p=parse(F);x=Q.unmark(w)
    if p is None or x is None:return bytearray()
    ts,groups=p;n=len(ts)
    if len(x)!=2*n+2:return bytearray()
    ans=[0]*n;seen={}
    for _,c in groups:
        for i,ID,s in c:
            j=seen.setdefault(ID,i);ans[i]=x[j+1]
    return Q.mark(ans)
def witness(F,assignment):
    ts,cs=parse(F);a=[0]*len(ts)
    for _,c in cs:
        for i,ID,s in c:a[i]=assignment[ID]
    return Q.mark(a)

rng=Random(2378);rows=0;lift=0;reverse=0
ids=[(1,), (1,0), (1,0,1), (1,)+(0,)*130+(1,)]
forms=[[],[[]],[[(ids[0],1)]],[[(ids[0],1)],[(ids[0],0)]],
       [[(ids[-1],0),(ids[0],1),(ids[-1],1)],[(ids[1],0)]]]
for _ in range(18):
    forms.append([[(rng.choice(ids[:3]),rng.randrange(2)) for _ in range(rng.randrange(5))] for _ in range(rng.randrange(1,4))])
for cs in forms:
    F=binary_cnf(cs);G=transform(F);n=len(toks(F))
    used=sorted({ID for c in cs for ID,s in c})
    for v in product((0,1),repeat=len(used)):
        w=witness(F,dict(zip(used,v)));good=bin_val(F,w)
        assert good==all(any(bool(dict(zip(used,v))[ID])==bool(s) for ID,s in c) for c in cs)
        if good:
            x=forward(F,w);assert Q.val(G,x);assert backward(F,x)==w;lift+=1
            # Flip unused holes including pad x0; genuine assignment remains valid.
            a=Q.unmark(x);a[0]^=1;x2=Q.mark(a)
            assert Q.val(G,x2);assert bin_val(F,backward(F,x2));reverse+=1
        rows+=1
    print('binary tokens',n,'historical marked bits',len(G),'used IDs',len(used),flush=True)
# malformed encodings map to actual unsat historical empty clause; empty formula legal.
bad=[bytearray(),Q.mark([0]),pack([1]),pack([0,2,4,6,1]),pack([0,2,5,1]),pack([0,2,5,6]),pack([7]),pack([0,0,1,1])]
for F in bad:
    assert parse(F) is None;assert transform(F)==pack([0,1])
    for w in (bytearray(),Q.mark([]),Q.mark([0]),Q.mark([1])):assert not Q.val(transform(F),w)
for r in range(77,1000):assert len(pad(r))==r
print('actual binary assignment controls',rows,'actual historical Val lifts',lift,'reverse padding variants',reverse,'malformed',len(bad),'padding arithmetic',923)
# Exact token-length-preserving historical -> binary conversion.
# Unary stroke count k (index k-1) becomes canonical binary 1 followed k-1 zeros.
def parse_hist(F):
    ts=toks(F)
    if ts is None:return None
    c=[];cs=[];i=0
    while i<len(ts):
        if ts[i]!=0:return None
        c=[];i+=1
        while i<len(ts) and ts[i]!=1:
            p=i
            if ts[i] not in (2,3):return None
            s=ts[i]==2;i+=1;k=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==k or i>=len(ts) or ts[i]!=5:return None
            c.append((p,i-k,s,i));i+=1
        if i>=len(ts):return None
        cs.append(c);i+=1
    return ts,cs
def tobinary(F):
    p=parse_hist(F)
    if p is None:return pack([0,1])
    ts,cs=p;out=list(ts)
    for c in cs:
        for i,k,s,end in c:
            out[i+1]=5;out[end]=6
    return pack(out)
def hist_to_occ(F,w):
    p=parse_hist(F);x=Q.unmark(w)
    if p is None or x is None or not Q.val(F,w):return bytearray()
    ts,cs=p;a=[0]*len(ts)
    for c in cs:
        for i,k,s,end in c:a[i]=x[k-1]
    return Q.mark(a)
def occ_to_hist(F,w):
    p=parse_hist(F);a=Q.unmark(w)
    if p is None or a is None or not bin_val(tobinary(F),w):return bytearray()
    ts,cs=p;mx=max((k for c in cs for i,k,s,end in c),default=0)
    x=[0]*mx
    for c in cs:
        for i,k,s,end in c:x[k-1]=a[i]
    return Q.mark(x)
checks=0
for _ in range(120):
    cs=[[(rng.randrange(5),rng.randrange(2)) for _ in range(rng.randrange(4))] for _ in range(rng.randrange(4))]
    F=Q.mark(N.encode_formula(cs));G=tobinary(F);assert len(F)==len(G)
    mx=max((i+1 for c in cs for i,s in c),default=0)
    for a in product((0,1),repeat=mx):
        x=Q.mark(a)
        if Q.val(F,x):
            w=hist_to_occ(F,x);assert bin_val(G,w);assert Q.val(F,occ_to_hist(F,w));checks+=1
print('actual token preserving inverse direction satisfying witness tests',checks)
