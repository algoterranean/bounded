from affine_scan import *
from random import Random
rng=Random(2690)
cases=0;coeffwidth=0
for T in [Tri((1,0,0),(0,1,0)),Tri((1,2,0),(2,0,3)),Tri((0,1,1),(2,3,0))]:
    for w in range(1,9):
        coeffwidth=max(coeffwidth,max(T.poly(w)).bit_length())
        for _ in range(16):
            lo=rng.randrange(1<<w);hi=rng.randrange(lo,1<<w)
            a=I3
            for p in reversed(range(lo,hi+1)):
                u=T.prefix(p,w);a=mul3(a,mul3(u,u))
            assert T.rang(lo,hi,w)==a
            cases+=1
    for w in range(9):
        A=tuple(rng.randrange(30) for _ in range(3))
        direct=I3
        for p in reversed(range(1<<w)):
            u=mul3(A,T.prefix(p,w));direct=mul3(direct,mul3(u,u))
        assert T.block(w,A)==direct
        cases+=1
print('symbolic U3 range/prefix checks',cases,'max coefficient bitwidth',coeffwidth,flush=True)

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

def direct(raw,H):
    c=int.from_bytes(raw,'little');L=c.bit_length();out=bytearray((H+7)//8);cnt=0
    for j in reversed(range(L)):
        cnt+=(raw[j>>3]>>(j&7))&1
        if 2*cnt>=L-j:out[j>>3]|=1<<(j&7)
    return bytes(out),L

samples=0
for N,G,ell in [(16,12,8),(16,15,9),(24,26,10)]:
    src=DAG(N);z,o=src.consts();out=src.band(z,o)
    pd,h=padded(src,out,G);raw=pack_bytes(pd);w=(N+G).bit_length();H=2*w*G
    assert int.from_bytes(raw,'little')==pd.pack(G)
    low=sum(p<<(w*(2*j+i)) for j,row in enumerate(pd.rows[:h]) for i,p in enumerate(row))
    expected,L=direct(raw,H);v=int.from_bytes(expected,'little')
    d,out=majority_table(N,G,ell,h,low,L)
    assert reference_table(d,ell)==v
    dr=pack_bytes(d)
    for j in [0,1,H-1,H,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(8)]]:
        assert physical_bytes(N,len(d.rows),dr,j)==(v>>j)&1
        samples+=1
    print('actual full majority address table',N,G,'significant size',L,'gates',len(d.rows),flush=True)

N=256;G=N*N;ell=24
src=DAG(N);z,o=src.consts();out=src.band(z,o)
pd,h=padded(src,out,G);raw=pack_bytes(pd);w=(N+G).bit_length();H=2*w*G
low=sum(p<<(w*(2*j+i)) for j,row in enumerate(pd.rows[:h]) for i,p in enumerate(row))
expected,L=direct(raw,H)
d,out=majority_table(N,G,ell,h,low,L)
print('same G candidate',len(d.rows),G,flush=True)
assert len(d.rows)+2<=G
d2,_=padded(d,out,G);r2=pack_bytes(d2)
for j in [0,1,2*w*h-1,2*w*h,L-1,L,H-1,H,(1<<ell)-1,*[rng.randrange(H) for _ in range(8)]]:
    assert physical_bytes(N,G,raw,j)==0
    val=(expected[j>>3]>>(j&7))&1 if j<H else 0
    assert physical_bytes(N,G,r2,j)==val
    samples+=2
print('same G actual unbounded prefix majority',len(d.rows),G,'physical samples total',samples,flush=True)
