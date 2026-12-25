"""Finite physical-event control for D319, not an arbitrary SAT solver.

Simulate a length-specific macro controller with a deterministic round-robin
block cache. No data bit is obtained without an actual physical load scan.
The example query tape may repeatedly access cached bits before extracting the
known unique-unit template's signs. Separately test the finite-control output
batch scans on an explicit common-gap family.
"""
from itertools import product
from random import Random
from math import ceil
OPEN,CLOSE,POS,NEG,STROKE,END = '000','001','010','011','100','101'
def lit(j,b): return (POS if b else NEG)+STROKE*j+END
def clause(xs): return OPEN+''.join(lit(*x) for x in xs)+CLOSE
def make(bits,r):
    m=len(bits); raw=''; positions={}
    for order in (range(1,m+1,2),range(2,m+1,2)):
        if order.start==2: raw += clause([(1,0),(1,1)])*r
        for j in order:
            # POS and NEG differ at last bit of sign token.
            positions[j]=len(raw)+6
            raw+=clause([(j,bits[j-1])])
    return raw,positions
def cache_reads(raw,positions,b,k,queries):
    tape='<'+raw+'>'; n=len(raw)
    h=0; steps=0; charge=0; slots={}; order=[]; vals=[]; peak=0
    for i in queries:
        block=(i-1)//b
        a=1+block*b;c=min(n,a+b-1)
        if block not in slots:
            if len(order)==k: del slots[order.pop(0)]
            old=h
            while h!=a:
                h += (1 if h<a else -1);steps+=1
            bits=''
            for j in range(a,c+1):
                assert h==j and tape[h] in '01'
                bits+=tape[h];steps+=1
                if j<c: h+=1
            slots[block]=bits;order.append(block)
            charge+=abs(a-old)+(c-a+1)
            assert h==c and steps==charge
        vals.append(int(slots[block][i-a]))
        peak=max(peak,sum(map(len,slots.values())))
        assert peak<=k*b
    # Last queries target the sign token, which is complement of truth.
    w=tuple(1-d for d in vals[-len(positions):]);steps+=len(w)+1
    assert steps==charge+len(w)+1
    return w,steps
def batches(raw,positions,B):
    tape='<'+raw+'>'; h=0; steps=0; out=[]; m=len(positions); n=len(raw)
    rev={i:j for j,i in positions.items()}
    for lo in range(1,m+1,B):
        assert h==0; hi=min(lo+B-1,m); buf={}
        while h<=n:
            if h in rev and lo<=rev[h]<=hi: buf[rev[h]]=1-int(tape[h])
            h+=1;steps+=1
        assert h==n+1 and len(buf)==hi-lo+1
        for j in range(lo,hi+1):out.append(buf[j]);steps+=1
        if hi<m:
            while h: h-=1;steps+=1
    steps+=1
    assert steps<=(2*n+2)*ceil(m/B)+m+1
    return tuple(out),steps
rng=Random(319); ct=bt=0
for m in range(2,8):
    for bits in product((0,1),repeat=m):
        raw,p=make(bits,m//2); n=len(raw)
        tail=[p[j] for j in range(1,m+1)]
        for b,k in ((1,1),(5,2),(9,3)):
            # A visits alternating two distant regions then known exact sign
            # positions. The output is offered only after all queries.
            q=[rng.randrange(1,n+1) for _ in range(6)]
            qs=(q[:2]*20)+q+tail
            w,t=cache_reads(raw,p,b,k,qs)
            assert w==bits
            ct+=1
        for B in range(1,m+1):
            w,t=batches(raw,p,B)
            assert w==bits and t<=(n+2)**2
            bt+=1
print('D319 cache and output-batch controls:',ct,bt)
