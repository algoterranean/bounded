"""Actual sharp finite truth/least witness and prefix first-failure
summaries on native literal code, then compact Teacher readback."""
from pathlib import Path
import struct
C=Path(__file__).resolve().parents[2]
src=C/"C2537_C2544/A2542/controls.py"
scope={"__file__":str(src)}
exec(src.read_text().split("checks=0;memo=0;pad_checks=0")[0],scope)
Builder=scope["Builder"];bit=scope["bit"];eval_code=scope["eval_code"]
address=scope["address"];address_wires=scope["address_wires"]

def sharp_exists(B,p):
    w=next((i for i in range(B+1) if p(i)),B+1)
    e=w<=B
    assert e==any(p(i) for i in range(B+1))
    if e:assert p(w) and all(not p(i) for i in range(w))
    return e,w

def least_false(B,p):
    m=next((i for i in range(B+1) if not p(i)),B+1)
    assert all(p(i) for i in range(min(m,B+1)))
    if m<=B:assert not p(m)
    return m

def cut(x,j):
    assert 0<=j<=x.bit_length()
    return x>>(x.bit_length()-j)

def summary(data):
    # Actual bit word has leading marker above all code bytes.
    nbits=8*len(data)
    x=(1<<nbits)|int.from_bytes(data,"little")
    L=x.bit_length()
    # A sharp nested predicate: an actual code bit one whose index
    # has a prior zero at a position within three earlier bits.
    def pred(i):
        return bit(data,i)==1 and any(bit(data,j)==0 for j in range(max(0,i-3),i))
    E,w=sharp_exists(nbits-1,pred)
    # Sharply bounded prefix property on actual canonical numeral.
    # This is globally tested over its own bit positions.
    def phi(u):
        q=u.bit_length()
        return all(((u>>(q-1-i))&1)==0 or i%4!=0 or i==0 for i in range(q))
    m=least_false(L,lambda j:phi(cut(x,j)))
    assert cut(x,0)==0 and cut(x,L)==x
    assert all(cut(x,j+1)//2==cut(x,j) for j in range(L))
    if m<=L and m!=0:assert phi(cut(x,m-1)) and not phi(cut(x,m))
    # Only these two binary indices and truth flag are retained.
    return E,w,m,L

def src(n,M,H,i):
    ell=(M-1).bit_length()
    if i==0:
        E,w,m,L=summary(b'\x01'*n)
        return [int(E)^((w>>0)&1)^((m>>0)&1)^(j&1) for j in range(M)]
    E,w,m,L=summary(H[0] if i==3 else H[i-1])
    mask=(w^m)%M;block=(w+m)%3
    return [bit(H[0] if i==3 else H[i-1],address(j,ell,mask,block))^int(E)^((m>>0)&1)^((j>>1)&1) for j in range(M)]

def teacher(n,M,H,i):
    ell=(M-1).bit_length();B=Builder(n)
    if i==0:
        E,w,m,L=summary(b'\x01'*n)
        out=B.XOR(0,B.const(int(E)^((w>>0)&1)^((m>>0)&1)))
    else:
        code=H[0] if i==3 else H[i-1]
        E,w,m,L=summary(code)
        mask=(w^m)%M;block=(w+m)%3
        R=B.rom(code,address_wires(B,ell,mask,block))
        out=B.XOR(B.XOR(R,1),B.const(int(E)^((m>>0)&1)))
    return B.code(out)

checks=0;repeat=0;sharpchecks=0;halves=0
# Exhaustive small sharp predicates independent of code fixture.
for B in range(8):
    for mask in range(1<<(B+1)):
        p=lambda i:bool((mask>>i)&1)
        e,w=sharp_exists(B,p)
        m=least_false(B,p)
        sharpchecks+=1
        if m<=B:assert all(p(i) for i in range(m))
for n,M in ((10,32),(16,64),(19,128)):
    H=[];memo={}
    for i in range(4):
        y=tuple(src(n,M,H,i))
        if y in memo:C0=memo[y];repeat+=1
        else:C0=teacher(n,M,H,i);memo[y]=C0
        for j,b in enumerate(y):
            assert eval_code(C0,j)==b;checks+=1
        H.append(C0)
        E,w,m,L=summary(C0)
        halves+=L
        _,g,_=struct.unpack_from('<III',C0)
        assert g<n**4
        print("actual sharp source round",n,M,i+1,"literal gates",g,"short indices",w,m,"chain length",L)
print("actual sharp-source/preimage bits",checks,"memo repeated replies",repeat)
print("exhaustive short-range sharp/first-failure predicates",sharpchecks)
print("actual native-code canonical prefix halving checks",halves)
