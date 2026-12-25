"""Finite arithmetic and header-lookup controls for PI-8b. No oracle solver."""
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")

def b(h):
    y=isqrt(isqrt(h**5))
    assert y**4<=h**5<(y+1)**4
    return y

def budget(q,H):
    L=q.bit_length()-1
    d=(q+1).bit_length()
    m=q+1+36*q*(2*d+14)
    k,ell=L-5,L//2
    capacity=m>>20
    assert capacity>=b(H)
    s=H
    chunks=0
    scales=0
    while b(s)<=capacity:
        chunks+=(2*b(s)+3+ell-1)//ell
        s*=2
        scales+=1
    S=s//2
    assert b(S)<=capacity<b(2*S) and 4*b(S)>=capacity
    assert S<q and scales<=L
    assert chunks < 1<<k
    return chunks

def carry(bits):
    data=list(bits)
    for i in reversed(range(len(data))):
        if data[i]=="0":
            data[i]="1"
            return "".join(data)
        data[i]="0"
    # Positive variable-length stream index on overflow.
    data[0]="1"
    return "".join(data)+"0"

def replay(H,S,k,ell):
    h=H
    chunks=[]
    offsets={}
    want={}
    while h<=S:
        tag=("100101"*b(h))[:b(h)]
        want[h]=header="11"+"1"*b(h)+"0"+tag
        offsets[h]=len(chunks)
        for j in range(0,len(header),ell):
            chunks.append((header[j:j+ell],j+ell>=len(header)))
        h*=2
    assert len(chunks)<1<<k
    for n in range(H+1,4*S+2):
        h=H
        while h<S and min(n,S+1)>2*h:
            h*=2
        assert h<n and (n<=2*h or h==S)
        addr=format(offsets[h],f"0{k}b")
        actual=""
        while True:
            assert len(addr)==k
            suffix,stop=chunks[int(addr,2)]
            while suffix:
                actual+=suffix[0]
                suffix=suffix[1:]
            if stop:
                break
            addr=carry(addr)
        assert actual==want[h]
    return len(chunks)

if __name__=="__main__":
    count=0
    for L in [32,33,36,51,80,81,90,127,128,129,255,256,511]:
        for q in [(1<<L)+i for i in (-2,-1,0,1,2,1<<(L-1))]:
            for H in (2,8,17,64):
                budget(q,H)
                count+=1
    for i in range(1,2049):
        assert carry(format(i,'b'))==format(i+1,'b')
    print(count,2048,[replay(4,64,12,e) for e in (1,2,3,5,8,13)])
