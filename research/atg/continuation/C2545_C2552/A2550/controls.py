"""Actual global-scalar/summarized-local term fixture and compact Teacher.
Short summaries scan entire input/history; output bit circuits use their
actual once-computed values, never a table of proposed output bits."""
from pathlib import Path
import hashlib,struct
C=Path(__file__).resolve().parents[2]
src=C/"C2537_C2544/A2542/controls.py"
scope={"__file__":str(src)}
exec(src.read_text().split("checks=0;memo=0;pad_checks=0")[0],scope)
Builder=scope["Builder"];bit=scope["bit"];eval_code=scope["eval_code"]
address=scope["address"];address_wires=scope["address_wires"]

def summary(data):
    # Genuine global scalar functions; digest length fixed, count O(log length).
    cnt=sum(x.bit_count() for x in data)
    weighted=sum((i+1)*x for i,x in enumerate(data))
    return cnt&1,cnt,weighted,hashlib.sha256(data).digest()

def bits_to_bytes(w):
    b=bytearray((len(w)+7)//8)
    for i,w_i in enumerate(w):
        if w_i:b[i//8]|=1<<(i%8)
    return bytes(b)

def local_after_global(n,L,history,round):
    ell=(L-1).bit_length()
    if round==0:
        p,c,z,d=summary(bytes([255])*n)
        return [bit(d,j%256)^p^((j>>1)&1) for j in range(L)]
    if round==1 or round==4:
        p,c,z,d=summary(history[0])
        mask=c%L;block=z%3
        return [bit(history[0],address(j,ell,mask,block))^p^bit(d,j%256) for j in range(L)]
    if round==2:
        # Full actual value of a preceding local TERM, not a new global
        # circuit-evaluation oracle per output bit.
        earlier=local_after_global(n,L,history,1)
        p,c,z,d=summary(bits_to_bytes(earlier))
        mask=c%L;block=z%4
        return [bit(history[1],address(j,ell,mask,block))^p^bit(d,(j^7)%256) for j in range(L)]
    p,c,z,d=summary(b"".join(history[:3]))
    # Long output with globally determined short metadata; repeated
    # pattern and simple locality, not a short-output-only function.
    return [bit(d,(j^(c%256))%256)^p^((j>>2)&1) for j in range(L)]

def digest_rom(B,d,ell,mask=0):
    # Literal low 8 index bits XOR mask, with high index bits zero if absent.
    addr=[]
    for j in range(8):
        b=(mask>>j)&1
        if j<ell:addr.append((B.NOT(j) if b else j,None))
        else:addr.append((B.const(b),b))
    return B.rom(d,addr)

def teacher(n,L,history,round):
    ell=(L-1).bit_length();B=Builder(n)
    if round==0:
        p,c,z,d=summary(bytes([255])*n)
        out=B.XOR(B.XOR(digest_rom(B,d,ell),B.const(p)),1)
    elif round==1 or round==4:
        p,c,z,d=summary(history[0]);mask=c%L;block=z%3
        R=B.rom(history[0],address_wires(B,ell,mask,block))
        out=B.XOR(B.XOR(R,B.const(p)),digest_rom(B,d,ell))
    elif round==2:
        earlier=local_after_global(n,L,history,1)
        p,c,z,d=summary(bits_to_bytes(earlier));mask=c%L;block=z%4
        R=B.rom(history[1],address_wires(B,ell,mask,block))
        out=B.XOR(B.XOR(R,B.const(p)),digest_rom(B,d,ell,7))
    else:
        p,c,z,d=summary(b"".join(history[:3]))
        out=B.XOR(B.XOR(digest_rom(B,d,ell,c%256),B.const(p)),2)
    return B.code(out)

checks=0;memo=0;_,_,_,_=summary(bytes(1))
# Every bit can change parity, including last bit after arbitrarily long common prefix.
nonlocal_checks=0
for N in (8,100,1000):
    a=bytes(N)
    for q in (0,N//2,N-1):
        b=bytearray(a);b[q]=1
        assert summary(a)[0]!=summary(b)[0] and summary(a)[1]!=summary(b)[1]
        nonlocal_checks+=1

for n,L in ((10,32),(16,64),(19,128)):
    H=[];seen={}
    for round in range(5):
        y=tuple(local_after_global(n,L,H,round))
        if y in seen:C0=seen[y];memo+=1
        else:C0=teacher(n,L,H,round);seen[y]=C0
        for j,yj in enumerate(y):
            assert eval_code(C0,j)==yj;checks+=1
        nn,g,o=struct.unpack_from('<III',C0)
        assert g<n**4
        print("actual global summary round",n,L,round+1,"gates",g,"code bits",len(C0)*8)
        H.append(C0)
    # Global summaries on actual code compare distinct encodings of the
    # same prefix; header+padding affect actual term input identity.
    old=H[0];nn,g,out=struct.unpack_from('<III',old)
    padded=struct.pack('<III',nn,g+73,out)+old[12:]+b'\x00'*(73*9)
    assert summary(old)!=summary(padded)
    for j in range(L):
        assert eval_code(old,j)==eval_code(padded,j);nonlocal_checks+=1
print("actual global-summary proposal/preimage entries",checks,"memoized words",memo)
print("global-sensitive parity/count and literal padding controls",nonlocal_checks)
