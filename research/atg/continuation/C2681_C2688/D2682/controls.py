from marked_scan import *
from random import Random
rng=Random(2682)

def pack_bytes(d):
    w=(d.n+len(d.rows)).bit_length();out=bytearray();acc=bits=0
    for row in d.rows:
        for p in row:
            acc|=p<<bits;bits+=w
            while bits>=8:
                out.append(acc&255);acc>>=8;bits-=8
    if bits:out.append(acc)
    return bytes(out)

def physical_bytes(N,G,raw,x):
    w=(N+G).bit_length();mask=(1<<w)-1
    wires=[(x>>i)&1 for i in range(N)];acc=bits=pos=0
    def field():
        nonlocal acc,bits,pos
        while bits<w:acc|=raw[pos]<<bits;pos+=1;bits+=8
        a=acc&mask;acc>>=w;bits-=w
        return a
    for _ in range(G):
        a,b=field(),field();wires.append(1-wires[a]*wires[b])
    return wires[-1]

def padded(d,out,G):
    d=d.clone();missing=G-len(d.rows);assert missing>=2
    if missing%2:
        na=d.neg(out);one=d.nand(out,na);out=d.nand(na,one);missing-=3
    h=len(d.rows)
    for _ in range(missing//2):out=d.neg(d.neg(out))
    return d,h

def sources(N,G):
    ds=[];hs=[]
    for bit in [False,True]:
        d=DAG(N);z,o=d.consts();out=d.band(o,o) if bit else d.band(z,o)
        if bit:out=d.band(out,o)
        pd,h=padded(d,out,G);ds.append(pd);hs.append(h)
    H=max(hs);w=(N+G).bit_length()
    lows=[sum(p<<(w*(2*j+i)) for j,row in enumerate(d.rows[:H]) for i,p in enumerate(row)) for d in ds]
    return ds,H,lows

def reverse_machine(r,op):
    # State0 marker not yet seen; states1 and2 active parity.
    tau={};mu={}
    for sym in product((0,1),repeat=r):
        bit=op(sym)
        tau[sym]=(0,1+bit,1+(1^bit))
        mu[sym]=(1+bit,1+bit,1+(1^bit))
    return tau,mu,0,[False,False,True],3

def cascade_machine(r,op,tback):
    # Forward running parity; backward machine scans its output.
    m=Monoid(*tback)
    states=[(f,None) for f in (0,1)]+[(f,A) for f in (0,1) for A in m.maps]
    ids={s:i for i,s in enumerate(states)}
    tau={};mu={}
    for sym in product((0,1),repeat=r):
        bit=op(sym)
        a=[];b=[]
        for f,A in states:
            v=f^bit
            a.append(ids[(v,None if A is None else then(m.T[v],A))])
            b.append(ids[(v,m.T[v] if A is None else then(m.T[v],A))])
        tau[sym]=tuple(a);mu[sym]=tuple(b)
    return tau,mu,0,[A is not None and bool(A[0]) for f,A in states],len(states)

def direct_expected(raws,H,op,tback=None):
    # Independently materialize the forward and backward state words.
    tmp=bytearray((H+7)//8);result=bytearray((H+7)//8)
    f=0;b=0
    if tback is not None:
        for j in reversed(range(H)):
            f^=op(tuple((raw[j>>3]>>(j&7))&1 for raw in raws))
            if f:tmp[j>>3]|=1<<(j&7)
        for j in range(H):
            bit=(tmp[j>>3]>>(j&7))&1;b=tback[bit][b]
            if b:result[j>>3]|=1<<(j&7)
    else:
        for j in range(H):
            b^=op(tuple((raw[j>>3]>>(j&7))&1 for raw in raws))
            if b:result[j>>3]|=1<<(j&7)
    return bytes(result)

mchecks=0
for m in [Monoid((0,0),(1,0)),Monoid((0,1),(1,0)),Monoid((0,2,1),(1,0,0))]:
    for w in range(1,9):
        for _ in range(12):
            lo=rng.randrange(1<<w);hi=rng.randrange(lo,1<<w)
            acc=m.I
            for p in reversed(range(lo,hi+1)):
                u=m.prefix(p,w);acc=then(acc,then(u,u))
            assert rang_hi_direct(m,lo,hi,w)==acc
            mchecks+=1
print('variable-upper monoid exact range controls',mchecks,flush=True)
checks=0;cases=0
op=lambda sym:int(any(sym))
machines=[('reverse OR parity',reverse_machine(2,op),None),('forward/back parity',cascade_machine(2,op,((0,1),(1,0))),((0,1),(1,0))),('forward/back reset flip',cascade_machine(2,op,((0,0),(1,0))),((0,0),(1,0)))]
for N,G,ell in [(16,12,8),(16,15,9)]:
    ds,h,lows=sources(N,G);raws=[pack_bytes(d) for d in ds];H=2*(N+G).bit_length()*G
    assert all(int.from_bytes(raw,'little')==d.pack(G) for raw,d in zip(raws,ds))
    for title,machine,tback in machines:
        tau,mu,initial,accept,q=machine
        d,out=marked_table(N,G,ell,h,lows,tau,mu,initial,accept,q)
        expected=direct_expected(raws,H,op,tback);v=int.from_bytes(expected,'little')
        assert reference_table(d,ell)==v
        rd=pack_bytes(d)
        for j in [0,1,H-1,H,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(3)]]:
            assert physical_bytes(N,len(d.rows),rd,j)==(v>>j)&1
            checks+=1
        print(title,'states',q,'complete table',N,G,'compact gates',len(d.rows),flush=True)
        cases+=1
# Same paid G for first two actual code replies plus third reverse OR parity source.
N=512;G=N*N;ell=27
ds,h,lows=sources(N,G);raws=[pack_bytes(d) for d in ds];H=2*(N+G).bit_length()*G
tau,mu,initial,accept,q=machines[0][1]
d,out=marked_table(N,G,ell,h,lows,tau,mu,initial,accept,q)
print('same G candidate',len(d.rows),G,flush=True)
if len(d.rows)+2<=G:
    d2,_=padded(d,out,G);rd=pack_bytes(d2);v=direct_expected(raws,H,op)
    w=(N+G).bit_length()
    for j in [0,1,2*w*h-1,2*w*h,H-1,H,(1<<ell)-1,*[rng.randrange(H) for _ in range(9)]]:
        assert physical_bytes(N,G,raws[0],j)==0
        assert physical_bytes(N,G,raws[1],j)==1
        assert physical_bytes(N,G,rd,j)==((v[j>>3]>>(j&7))&1 if j<H else 0)
        checks+=3
    print('actual same G three responses',len(d.rows),G,flush=True)
else:print('same G too small; larger finite bound needed',flush=True)
print('complete marked tables',cases,'sampled physical checks',checks,flush=True)
