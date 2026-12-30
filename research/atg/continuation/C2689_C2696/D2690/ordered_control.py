from affine_scan import *
# Exact noncommuting U3 state on literal prior code; small complete table.
N=16;G=12;ell=8
src=DAG(N);z,o=src.consts();out=src.band(z,o)
h=len(src.rows)+(3 if (G-len(src.rows))%2 else 0)
c=pad(src.clone(),out,G);w=(N+G).bit_length();P=2*w*h
low=c&((1<<P)-1);L=c.bit_length()
d,out=ordered_table(N,G,ell,h,low,L)
expected=0;a=b=C=0
for j in reversed(range(L)):
    if (c>>j)&1:b+=1;C+=a
    else:a+=1
    if 2*C>=a*b:expected|=1<<j
assert reference_table(d,ell)==expected
print('actual noncommuting U3 ordered-subword address complete table',1<<ell,'compact gates',len(d.rows),flush=True)
# Same historical little-endian parent codec via linear streaming writer.
# This large circuit is intentionally a separate finite calibration cap.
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
raw=pack_bytes(d)
for j in [0,1,2,2*w*h-1,2*w*h,L-1,L,(1<<ell)-1]:
    assert physical_bytes(N,len(d.rows),raw,j)==(expected>>j)&1
print('actual noncommuting U3 physical samples',8)
