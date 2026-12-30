"""Literal TT preimages for actual local-bit adaptive source terms.
ROM wires expose previous actual gate-code bytes, not proposal tables."""
from pathlib import Path
import struct
C=Path(__file__).resolve().parents[2]
scope={"__name__":"root2527_parser"}
exec((C/"C2521_C2528/ROOT2527/controls.py").read_text(),scope)
eval_code=scope["eval_code"]

class Builder:
    def __init__(self,n):
        self.n=n;self.g=[];self.z=self.add(0);self.o=self.add(1,self.z)
    def add(self,op,a=0,b=0):
        self.g.append((op,a,b));return self.n+len(self.g)-1
    def NOT(self,a):return self.add(1,a)
    def AND(self,a,b):return self.add(2,a,b)
    def OR(self,a,b):return self.add(3,a,b)
    def XOR(self,a,b):return self.AND(self.OR(a,b),self.NOT(self.AND(a,b)))
    def code(self,out):
        return struct.pack('<III',self.n,len(self.g),out)+b''.join(struct.pack('<BII',*g) for g in self.g)
    def const(self,b):return self.o if b else self.z
    def rom(self,code,addrs):
        # Each address wire is (gate index, known constant or None).
        # Scan only compact nonzero bits, no padded range enumeration.
        result=self.z
        for a in range(min(8*len(code),2**len(addrs))):
            if not bit(code,a):continue
            if any(c is not None and c!=((a>>j)&1) for j,(w,c) in enumerate(addrs)):continue
            z=self.o
            for j,(wire,c) in enumerate(addrs):
                if c is None:z=self.AND(z,wire if (a>>j)&1 else self.NOT(wire))
            result=self.OR(result,z)
        return result

def bit(code,i):
    return (code[i//8]>>(i%8))&1 if 0<=i<8*len(code) else 0

def address(j,ell,mask,block):
    return (block<<ell)|(j^mask)

def address_wires(B,ell,mask,block):
    out=[]
    for i in range(ell):out.append((B.NOT(i) if (mask>>i)&1 else i,None))
    for i in range(max(1,block.bit_length())):
        b=(block>>i)&1;out.append((B.const(b),b))
    return out

def local_source(n,L,history,round):
    """Independent source evaluator on each literal index. History code
    bits are random accessed via a fixed number of local probes."""
    ell=(L-1).bit_length()
    if round==0:return [((j&1)^((j>>2)&1)^(n&1)) for j in range(L)]
    if round==1:
        mask=len(history[0])%L
        return [bit(history[0],address(j,ell,mask,1))^((j>>1)&1) for j in range(L)]
    if round==2:
        a=len(history[0])%L;b=len(history[1])%L
        return [bit(history[0],address(j,ell,a,0)) ^ bit(history[1],address(j,ell,b,2)) ^ (j&1) for j in range(L)]
    # Deliberately repeat the round-2 local term, without evaluating a history circuit.
    mask=len(history[0])%L
    return [bit(history[0],address(j,ell,mask,1))^((j>>1)&1) for j in range(L)]

def teacher_code(n,L,history,round):
    ell=(L-1).bit_length();B=Builder(n)
    if round==0:
        out=B.XOR(B.XOR(0,2),B.const(n&1))
    elif round==1:
        mask=len(history[0])%L
        R=B.rom(history[0],address_wires(B,ell,mask,1))
        out=B.XOR(R,1)
    elif round==2:
        a=len(history[0])%L;b=len(history[1])%L
        R=B.rom(history[0],address_wires(B,ell,a,0))
        S=B.rom(history[1],address_wires(B,ell,b,2))
        out=B.XOR(B.XOR(R,S),0)
    else:return teacher_code(n,L,history,1)
    return B.code(out)

checks=0;memo=0;pad_checks=0
for n,L in ((10,32),(16,64),(19,128)):
    history=[];memo_lookup={}
    for i in range(4):
        y=tuple(local_source(n,L,history,i))
        if y in memo_lookup:code=memo_lookup[y];memo+=1
        else:code=teacher_code(n,L,history,i);memo_lookup[y]=code
        assert all(eval_code(code,j)==v for j,v in enumerate(y));checks+=L
        _,g,out=struct.unpack_from('<III',code)
        assert g<n**4
        history.append(code)
        print("adaptive local term n",n,"L",L,"round",i+1,"literal gates",g,"code bits",8*len(code))
    # Actual regular padding: same output, header count adjusted, appended
    # zero-gate records. Compact nonzero prefix + all-zero tail is exact.
    old=history[0];nn,g,out=struct.unpack_from('<III',old);N=g+73
    compact=struct.pack('<III',nn,N,out)+old[12:]
    padded=compact+b'\x00'*(9*(N-g))
    assert len(padded)==12+9*N
    for j in range(L):
        assert eval_code(padded,j)==eval_code(old,j);pad_checks+=1
    for i in range(8*len(padded)):
        assert bit(compact,i)==bit(padded,i);pad_checks+=1
print("actual local source/preimage entries",checks,"memoized repeated word replies",memo)
print("actual regular padded code bit/output checks",pad_checks)
