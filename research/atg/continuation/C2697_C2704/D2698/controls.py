from group_scan import *
from random import Random
rng=Random(2698)
checks=0
for T in [Tri((1,0,0),(0,1,0)),Tri((1,2,0),(2,0,3))]:
    for w in range(2,9):
        for _ in range(32):
            lo=rng.randrange(1<<w);hi=rng.randrange(lo,1<<w)
            assert fast_range(T,lo,hi,w)==T.rang(lo,hi,w)
            checks+=1
print('unitriangular prefix cancellation checks',checks,flush=True)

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

def expected_order(raws,H):
    L=max(int.from_bytes(raw,'little').bit_length() for raw in raws)
    out=bytearray((H+7)//8);a=b=c=0
    for j in reversed(range(L)):
        bit=any((raw[j>>3]>>(j&7))&1 for raw in raws)
        if bit:b+=1;c+=a
        else:a+=1
        if 2*c>=a*b:out[j>>3]|=1<<(j&7)
    return bytes(out),L

samples=0
for N,G,ell in [(16,12,8),(16,15,9),(24,26,10)]:
    ds,h,lows=sources(N,G);raws=[pack_bytes(d) for d in ds];H=2*(N+G).bit_length()*G
    assert all(int.from_bytes(raw,'little')==d.pack(G) for raw,d in zip(raws,ds))
    expected,L=expected_order(raws,H);v=int.from_bytes(expected,'little')
    d,out=ordered_multi(N,G,ell,h,lows,L)
    assert reference_table(d,ell)==v
    raw=pack_bytes(d)
    for j in [0,1,H-1,H,L-1,L,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(3)]]:
        assert physical_bytes(N,len(d.rows),raw,j)==(v>>j)&1
        samples+=1
    print('actual two-code U3 full table',N,G,'compact gates',len(d.rows),flush=True)

# Select a common G that fits the optimized compiler, without yet
# materializing the source code.  Compile size depends only on small
# irregular block and the shared regular tail.
for N,k in [(128,3)]:
    G=N**k;ell=(N*G).bit_length()-1
    if G>2**21:break
    # Actual first source code constant 0/1; only compact prefix needed.
    lowrow=[];hs=[];w=(N+G).bit_length()
    for bit in (False,True):
        d=DAG(N);z,o=d.consts();out=d.band(o,o) if bit else d.band(z,o)
        if bit:out=d.band(out,o)
        if (G-len(d.rows))%2:
            na=d.neg(out);one=d.nand(out,na);out=d.nand(na,one)
        lowrow.append((d,out));hs.append(len(d.rows))
    h=max(hs);lows=[]
    for d,out in lowrow:
        while len(d.rows)<h:out=d.neg(d.neg(out))
        assert len(d.rows)==h
        lows.append(sum(p<<(w*(2*j+i)) for j,row in enumerate(d.rows) for i,p in enumerate(row)))
    L=2*w*(G-1)+w+(N+G-2).bit_length()
    d,out=ordered_multi(N,G,ell,h,lows,L)
    print('same G candidate',N,k,len(d.rows),G,flush=True)
    if len(d.rows)+2>G:continue
    # Avoid materializing huge direct output table: evaluate selected
    # expected U3 prefixes by exact numeric interval states.
    T=Tri((1,0,0),(0,1,0));P=2*w*h;top=N+G-2;bottom=N+h-1
    init=mul3(T.prefix(top,top.bit_length()),T.prefix(top,w))
    low=lows[0]|lows[1]
    def expected(j):
        if j>=L:return False
        topstart=2*w*(G-1)
        if j>=topstart:
            A=I3
            for t in reversed(range(j,L)):A=mul3(A,T.T[(top>>(t%w))&1])
        elif j<P:
            A=mul3(init,T.rang(bottom,top-1,w))
            for t in reversed(range(j,P)):A=mul3(A,T.T[(low>>t)&1])
        else:
            f=j//w;p=N+f//2-1;off=j%w
            A=mul3(init,T.rang(p+1,top-1,w)) if p<top-1 else init
            if f%2==0:A=mul3(A,T.prefix(p,w))
            for t in reversed(range(off,w)):A=mul3(A,T.T[p>>t&1])
        return 2*A[2]>=A[0]*A[1]
    d2,_=padded(d,out,G);r2=pack_bytes(d2)
    pts=[0,P,L-1,L,*[rng.randrange(L) for _ in range(2)]]
    for j in pts:
        assert physical_bytes(N,G,r2,j)==expected(j)
        samples+=1
    # The source code replies are defined by exact historical padding;
    # check actual physical output of both at a few addresses.
    for bit,(pd,_out) in enumerate(lowrow):
        p2,_=padded(pd,_out,G);rr=pack_bytes(p2)
        for j in [0,L-1]:assert physical_bytes(N,G,rr,j)==bit;samples+=1
    print('actual same-G third U3 reply',len(d.rows),G,'physical samples total',samples,flush=True)
    break
else:print('no same G candidate verified',flush=True)
print('counted physical samples',samples,flush=True)
