"""Actual native NO counter, succinct random access to complete Q receipt."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def counter(m):
    assert m>=1
    r,c,q=m+1,m+2,m+3
    rows=[]
    for state in range(q):
      for a in range(4):
       for w in product(range(3),repeat=5):
        z=w[0]
        if state==0: dst,write,move=1,0,2
        elif state<=m: dst,write,move=(state+1,1,2) if state<m else (r,1,0)
        elif state==r: dst,write,move=(c,z,2) if z==0 else (r,z,0)
        else:
            dst,write,move=(q+1,0,1) if z==0 else ((r,2,0) if z==1 else (c,1,2))
        rows.append(N.Row(dst,(write,0,0,0,0,1,move,1,1,1,1)))
    return N.serialize(rows,q,5)

def elapsed(m):return 4*(1<<m)+m-2
def start(m,v):return 2*m+1+4*v-2*v.bit_count()
def state_at(m,t):
    # return state, head, active digits encoded as v (all initialized),
    # and number of actually initialized cells.
    r,c,q=m+1,m+2,m+3
    if t==0:return 0,0,0,0
    if t<=m:return t,t,0,t-1
    if t<=2*m:return r,2*m-t,0,m
    last=(1<<m)-1
    lo,hi=0,last
    while lo<hi:
        mid=(lo+hi+1)//2
        if start(m,mid)<=t:lo=mid
        else:hi=mid-1
    v=lo;u=t-start(m,v)
    j=m if v==last else ((v+1)&-(v+1)).bit_length()-1
    if u<=j:
        return c,u+1,v-(1<<u)+1,m
    if v==last:
        assert u==m+1
        return q+1,m+1,0,m
    assert u<=2*j+1
    return r,2*j+1-u,v+1,m

def tracebit(m,n,i):
    q=m+3;T=elapsed(m);rank=(q+2)*N.width(q);wid=q+2+n+2+15*(T+1)
    if i<rank:
        k,b=divmod(i,N.width(q));return (k>>(N.width(q)-1-b))&1
    j,b=divmod(i-rank,wid)
    if j==T+1:
        assert b==0
        return 1
    st,h,v,k=state_at(m,j)
    if b<q+2:return int(b==st)
    b-=q+2
    if b<n+2:return int(b==0)
    b-=n+2
    if b<5*(T+1):
        tape,pos=divmod(b,T+1);return int(pos==(h if tape==0 else 0))
    tape,off=divmod(b-5*(T+1),2*(T+1));pos,which=divmod(off,2)
    z=(1+((v>>(pos-1))&1)) if tape==0 and 1<=pos<=k else 0
    return (z>>(1-which))&1

def clkbit(n,T,d,i):
    row,b=divmod(i,T+1)
    if row==d+1:
        assert b==0
        return 1
    v=1
    for _ in range(row):v=min(T,v*(n+2))
    return int(b==v)

def fieldlens(m,n,d):
    T=elapsed(m)
    return [T,d,1,Q.shape(m+3,n,T),(d+1)*(T+1)+1,1]

def packedbit(m,n,d,i):
    T=elapsed(m)
    for f,l in enumerate(fieldlens(m,n,d)):
        if i<l:return 1
        if i==l:return 0
        i-=l+1
        if i<l:
            if f in (0,1,5):return 1
            if f==2:return 0
            if f==3:return tracebit(m,n,i)
            return clkbit(n,T,d,i)
        i-=l
    assert i<7
    return 1

def encode(ws):
    z=bytearray([1])
    for w in reversed(ws):z=bytearray([1]*len(w)+[0])+bytearray(w)+z+bytearray([1])
    return z

# Small, noncryptographic many-to-one circuit: AND and XOR output for pairs.
def preimage_formula(m,y):
    C=[];g=[]
    for j in range(0,m-1,2):
        z=m+len(g);g.append((j,j+1,'AND'))
        g.append((j,j+1,'XOR'))
    for a,(i,j,op) in enumerate(g,m):
        for u,v in product(range(2),repeat=2):
            w=(u&v) if op=='AND' else (u^v)
            C.append([(i,1-u),(j,1-v),(a,w)])
    # Pin actual gate outputs, and last input if odd.
    out=list(range(m,m+len(g)))+([m-1] if m%2 else [])
    C += [[(i,b)] for i,b in zip(out,y)]
    C += [[(i,0),(i,1)] for i in range(m)]
    return N.encode_formula(C),g

def forward(x):
    m=len(x);z=[]
    for j in range(0,m-1,2):z.extend((x[j]&x[j+1],x[j]^x[j+1]))
    return tuple(z+([x[-1]] if m%2 else []))

cases=rows_checked=bits=access=preimages=0
for m in range(1,6):
    E=counter(m);q,rs=N.parse(E,5);d=m+3
    for y in sorted(set(forward(x) for x in product(range(2),repeat=m))):
        F,g=preimage_formula(m,y);n=len(F)
        M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        hist=[Q.snap(M)]
        while M.s<q:
            M.step();hist.append(Q.snap(M))
        T=elapsed(m)
        assert M.t==T and M.s==q+1 and T<=(n+2)**d
        for t,s,h,H,C in hist:
            ss,h0,v,k=state_at(m,t)
            assert (s,h,H,C)==(ss,0,(h0,0,0,0,0),(tuple((j,1+((v>>(j-1))&1))for j in range(1,k+1)),(),(),(),()))
            rows_checked+=1
        rec=Q.build(E,F,hist,d)
        invalid=Q.mark([])
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),invalid,rec)
        # second challenge obtains a satisfying assignment by exhaustive seed inversion.
        x=next(x for x in product(range(2),repeat=m) if forward(x)==y)
        w=tuple(x)+tuple((x[i]&x[j]) if op=='AND' else (x[i]^x[j]) for i,j,op in g)
        assert N.raw_verify(F,w)
        assert not Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w),rec)
        preimages+=1
        p=encode([[1]*T,[1]*d,[0],rec.trace,rec.clock,rec.assignment])
        assert len(p)==2*sum(fieldlens(m,n,d))+13
        # All bits of small actual receipts; sampled large ones, every row checked above.
        ix=range(len(p)) if m<=2 else sorted(set(range(0,len(p),max(1,len(p)//4000)))|{len(p)-1})
        for i in ix:
            assert packedbit(m,n,d,i)==p[i]
            access+=1
        bits+=len(p);cases+=1
print('literal counter NO repeat games',cases,'actual full rows',rows_checked,'packed bits',bits,'random accesses checked',access,'real second witnesses',preimages)
# Sparse astronomical horizon probes (explicitly not whole physical trace checks).
# Independent single-step semantics on 1 work tape, all other tapes inert.
import random
rng=random.Random(3389)
sparse=0;totality=0
for m in (16,32,64,128,256):
    T=elapsed(m);r,c,q=m+1,m+2,m+3
    ts=[0,1,m,m+1,2*m,2*m+1,T-2,T-1]
    ts += [rng.randrange(T) for _ in range(250)]
    for t in ts:
        s,h,v,k=state_at(m,t)
        tape={j:1+((v>>(j-1))&1) for j in range(1,k+1)}
        z=tape.get(h,0)
        if s==0:dst,w,mv=1,0,2
        elif 1<=s<=m:dst,w,mv=(s+1,1,2) if s<m else (r,1,0)
        elif s==r:dst,w,mv=(c,z,2) if z==0 else (r,z,0)
        else:dst,w,mv=(q+1,0,1) if z==0 else ((r,2,0) if z==1 else (c,1,2))
        if w:tape[h]=w
        else:tape.pop(h,None)
        ss,hh,vv,kk=state_at(m,t+1)
        assert dst==ss and max(0,h+mv-1)==hh
        assert tape=={j:1+((vv>>(j-1))&1) for j in range(1,kk+1)}
        sparse+=1
    # full packed outer indexing remains physically short to query,
    # but the word itself is astronomical.
    n=m;d=m+3;size=2*sum(fieldlens(m,n,d))+13
    assert (n+2)**d>=T and size.bit_length()<4*m+50
    for _ in range(100):
        b=packedbit(m,n,d,rng.randrange(size));assert b in (0,1)
        totality+=1
print('sparse huge-time local transitions',sparse,'packed-bit totality probes',totality)
