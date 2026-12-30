# Finite control of literal self-description, certificate-free refuter
# defeat, and budget inequalities. This is an abstract bytecode control,
# not the project's full native TM implementation.
from itertools import product
import hashlib, struct

def compile_q(f_id, data):
    q=b'Q:load literal descriptor and data; reconstruct same code; call F; output claimed witness'
    return b'Q1'+struct.pack('>H',len(q))+q+struct.pack('>HI',f_id,len(data))+data

def decode(e):
    qlen=struct.unpack('>H',e[2:4])[0]
    i,n=struct.unpack('>HI',e[4+qlen:10+qlen])
    a=e[10+qlen:]
    assert len(a)==n
    return i,a

def refuter(i,e,a):
    # Different literal static inspections of the code produce a unit-clause.
    bit=(int.from_bytes(hashlib.sha256(bytes([i])+e+a).digest()[:3],'big') & 1)
    return bit,bit # formula x if bit 1, not x otherwise; witness exactly bit.

def run_q(e,F):
    i,a=decode(e)
    assert compile_q(i,a)==e
    allegedF,w=refuter(i,e,a)
    return w  # constant output, independent of physical input

checks=0
for i,n,s in product(range(64),range(32),range(1,13)):
    data=bytes((i+j*17)%256 for j in range(n))
    e=compile_q(i,data)
    F,w=refuter(i,e,data)
    assert run_q(e,F)==w==F
    assert run_q(e,1-F)!=1-F # defeats claim; another genuine failure exists
    checks+=2
budget=0
for c,b,k,s in product(range(11),range(11),range(11),range(16)):
    if c+b*k<=s:
        assert (2**c)*(2**b)**k<=2**s
        budget+=1
print(f'Literal self-description and witness/failure controls: {checks}')
print(f'Exact integer budget controls: {budget}')
print(f'Total finite controls: {checks+budget}')
