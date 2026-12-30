from sparse_compiler import *
from random import Random
rng=Random(2658)
for k in range(200):
    terms=[(rng.randint(-1000,1000),rng.randint(0,300)) for _ in range(rng.randint(1,8))]
    if sum(c<<j for c,j in terms)<0:terms=[(-c,j) for c,j in terms]
    n=sum(c<<s for c,s in terms);runs=normalized_runs(terms)
    assert runs==one_runs(n)
    assert len(runs)<=2+sum(abs(c).bit_count() for c,_ in terms)*(3+len(terms).bit_length())
print("signed-gap sparse controls",200,flush=True)
# Byte-stream writer of exact D2634/D2626 packed little-endian fields.
# Independent linear-time implementation avoids repeated large integer shifts.
def pack_bytes(d):
    w=(d.n+len(d.rows)).bit_length()
    out=bytearray();acc=bits=0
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

N=10;ell=9;G=15
def mk(bit):
    d=DAG(N);z,o=d.consts();out=d.band(z,o) if bit==0 else d.band(o,o)
    h=len(d.rows)+(3 if (G-len(d.rows))%2 else 0)
    c=pad(d.clone(),out,G)
    assert c.bit_length()<=(1<<ell)
    for j in range(5):assert physical(N,G,c,j)==bit
    return reply_expr(N,G,c,h)
a,b=mk(0),mk(1)
checks=10;cases=0
for label,e in [('actual product',a.mul(b)),('actual quadratic expression',a.mul(a).add(a.mul(b)).add(b))]:
    d,out,runs=quotient_table(N,ell,e)
    assert out==d.n+len(d.rows)-1 and reference_table(d,ell)==e.value()
    raw=pack_bytes(d);assert len(raw)==(2*(N+len(d.rows)).bit_length()*len(d.rows)+7)//8
    for j in [0,1,2,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(4)]]:
        assert physical_bytes(N,len(d.rows),raw,j)==(e.value()>>j)&1
        checks+=1
    print(label,'numerator bits',e.numerator().bit_length(),'denom bits',e.den.bit_length(),'runs',len(runs),'gates',len(d.rows),'byte-packed samples',8,flush=True)
    cases+=1
# Cross-check native bitstream codec against original physical evaluator.
for G in range(5,10):
    d=DAG(N);z,o=d.consts();out=d.band(o,o)
    d.neg(out) if len(d.rows)<G else None
    while len(d.rows)<G:d.neg(d.n+len(d.rows)-1)
    raw=pack_bytes(d);c=int.from_bytes(raw,'little');assert c==d.pack(G)
    for j in range(5):
        assert physical(N,G,c,j)==physical_bytes(N,G,raw,j);checks+=1
print('full actual expression tables',cases,'total physical checks',checks,flush=True)
