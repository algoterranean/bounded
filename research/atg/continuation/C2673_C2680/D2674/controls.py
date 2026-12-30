from finite_state import *
from random import Random
rng=Random(2674)
# Noninvertible and permutation controls, including arbitrary
# 3-state finite automaton monoids and range endpoints.
checks=0
Ms=[Monoid((0,0),(1,0)),Monoid((0,1),(1,0)),Monoid((0,2,1),(1,0,0))]
for m in Ms:
    for w in range(1,9):
        for _ in range(12):
            lo=rng.randrange(1<<w);hi=rng.randrange(lo,1<<w)
            a=m.I
            for p in reversed(range(lo,hi+1)):
                u=m.prefix(p,w);a=then(a,then(u,u))
            assert m.rang(lo,hi,w)==a
            checks+=1
print('finite monoid range products',checks,flush=True)

def pack_bytes(d):
    w=(d.n+len(d.rows)).bit_length();out=bytearray();acc=bits=0
    for row in d.rows:
        for p in row:
            acc|=p<<bits;bits+=w
            while bits>=8:
                out.append(acc&255);acc>>=8;bits-=8
    if bits:out.append(acc)
    return bytes(out)

def physical_bytes(N,G,code,x):
    w=(N+G).bit_length();mask=(1<<w)-1
    wires=[(x>>i)&1 for i in range(N)]
    acc=bits=pos=0
    def field():
        nonlocal acc,bits,pos
        while bits<w:
            acc|=code[pos]<<bits;pos+=1;bits+=8
        a=acc&mask;acc>>=w;bits-=w
        return a
    for _ in range(G):
        a,b=field(),field()
        wires.append(1-wires[a]*wires[b])
    return wires[-1]

def padded(d,out,G):
    d=d.clone();missing=G-len(d.rows);assert missing>=2
    if missing%2:
        na=d.neg(out);one=d.nand(out,na);out=d.nand(na,one);missing-=3
    h=len(d.rows)
    for _ in range(missing//2):out=d.neg(d.neg(out))
    assert len(d.rows)==G and out==d.n+G-1
    w=(d.n+G).bit_length()
    low=sum(p<<(w*(2*j+i)) for j,row in enumerate(d.rows[:h]) for i,p in enumerate(row))
    return d,h,low

def scan_bytes(raw,H,m,initial,emit):
    out=bytearray((H+7)//8);state=initial
    for j in reversed(range(H)):
        b=(raw[j>>3]>>(j&7))&1
        state=m.T[b][state]
        if emit[state]:out[j>>3]|=1<<(j&7)
    return bytes(out)

def check_small(N,G,ell):
    global checks
    src=DAG(N);z,o=src.consts();out=src.band(z,o)
    pd,h,low=padded(src,out,G);raw=pack_bytes(pd);H=2*(N+G).bit_length()*G
    assert int.from_bytes(raw,'little')==pd.pack(G)
    for m,emit in [(Ms[0],[False,True]),(Ms[1],[False,True]),(Ms[2],[False,True,True])]:
        y=int.from_bytes(scan_bytes(raw,H,m,0,emit),'little')
        d,out=transducer_table(N,G,ell,h,low,m,0,emit)
        assert reference_table(d,ell)==y
        # For parity direct special compiler agrees exactly.
        if m is Ms[1]:
            p,o=parity_table(N,G,ell,h,low)
            assert reference_table(p,ell)==y
        dr=pack_bytes(d);Gc=len(d.rows)
        for j in [0,1,H-1,H,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(4)]]:
            assert physical_bytes(N,Gc,dr,j)==(y>>j)&1
            checks+=1
        print('small exact table',N,G,m.q,'gates',Gc,flush=True)
check_small(16,12,8)
check_small(16,15,9)

# Same actual G for an earlier code and finite-state output. Use genuine
# noninvertible reset/flip automaton; leading zero handling is built-in.
N=256;G=N*N;ell=24
src=DAG(N);z,o=src.consts();out=src.band(z,o)
pd,h,low=padded(src,out,G);raw=pack_bytes(pd);H=2*(N+G).bit_length()*G
for m,emit in [(Ms[0],[False,True]),(Ms[1],[False,True])]:
    d,out=transducer_table(N,G,ell,h,low,m,0,emit) if m is Ms[0] else parity_table(N,G,ell,h,low)
    print('same-budget candidate compact',len(d.rows),'G',G,flush=True)
    assert len(d.rows)+2<=G
    d2,_,_=padded(d,out,G);raw2=pack_bytes(d2)
    expected=scan_bytes(raw,H,m,0,emit)
    w=(N+G).bit_length()
    pts={0,1,2*w*h-1,2*w*h,H-1,H,(1<<ell)-1,*[rng.randrange(H) for _ in range(12)]}
    for j in pts:
        e=(expected[j>>3]>>(j&7))&1 if j<H else 0
        assert physical_bytes(N,G,raw,j)==0
        assert physical_bytes(N,G,raw2,j)==e
        checks+=2
    print('same budget actual noninvertible' if m is Ms[0] else 'same budget actual prefix parity',len(d.rows),'physical samples',2*len(pts),flush=True)
print('total range and physical checks',checks,flush=True)
