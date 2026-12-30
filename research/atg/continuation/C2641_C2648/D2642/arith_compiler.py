"""Paid actual NAND arithmetic in fixed-width table domain.
All gate indices refer to actual earlier rows, using D2634 DAG/codec.
"""
from compiler import DAG, correction, correction_bound, pad, physical, reference_table
from typing import Sequence

def const_pair(d):
    z,o=d.consts();return z,o

def choose(d,s,a,b): # if s then a else b
    return d.bor(d.band(s,a),d.band(d.neg(s),b))

def addConst(d,vec,k,z,o):
    """little-endian vector + constant; return low vector, carry."""
    c=z;out=[]
    for i,a in enumerate(vec):
        if (k>>i)&1:
            out.append(d.neg(d.xor(a,c)));c=d.bor(a,c)
        else:
            out.append(d.xor(a,c));c=d.band(a,c)
    return out,c

def guard_lt(d,vec,k,z,o):
    """vec interpreted as unsigned little-endian number < k."""
    if k<=0:return z
    if k>=1<<len(vec):return o
    _,carry=addConst(d,vec,(1<<len(vec))-k,z,o)
    return d.neg(carry)

def guard_eq(d,vec,k,z,o):
    if k<0 or k>=1<<len(vec):return z
    v=o
    for i,a in enumerate(vec):v=d.band(v,a if (k>>i)&1 else d.neg(a))
    return v

def interval(d,ell,lo,hi,z,o):
    """Indicator lo<=j<hi on all prefix assignments."""
    a=d.neg(guard_lt(d,list(range(ell)),lo,z,o))
    return d.band(a,guard_lt(d,list(range(ell)),hi,z,o))

def copy_remap(d,src,input_map,out):
    assert len(input_map)==d.n==src.n
    wire=list(input_map)
    for a,b in src.rows:wire.append(d.nand(wire[a],wire[b]))
    return wire[out]

def shift(d,out,ell,s,right):
    """New compact circuit for fixed shift of physical M-bit numeric table."""
    M=1<<ell
    d1=DAG(d.n);z,o=const_pair(d1)
    if s>=M:return d1,d1.band(z,o)
    if s==0:
        v=copy_remap(d1,d,list(range(d.n)),out)
        return d1,d1.band(v,o)
    low,carry=addConst(d1,list(range(ell)),s if right else M-s,z,o)
    guard=d1.neg(carry) if right else carry
    v=copy_remap(d1,d,low+[z]*(d.n-ell),out)
    return d1,d1.band(v,guard)

def carry_step(d,out,ell,y,successor=True):
    M=1<<ell;cap=1<<M
    if not (0<=y<cap):raise ValueError("unpaid word")
    if successor:
        if y+1>=cap:raise ValueError("ineligible output")
        k=((y+1)&-(y+1)).bit_length()-1
    else:
        if y==0:return d.clone(),out
        k=(y&-y).bit_length()-1
    d1=d.clone();z,o=const_pair(d1)
    toggle=interval(d1,ell,0,k+1,z,o)
    return d1,d1.xor(out,toggle)

def add_short(d,out,ell,y,b,q,p):
    """Actual numerical add, one summand of <=S=2^q bits."""
    M=1<<ell;S=1<<q
    assert 0<=b<1<<S and y+b<1<<M
    mask=(1<<S)-1;low=(y&mask)+b
    patch=(y&mask)^(low&mask)
    d1=d.clone();delta=correction(d1,ell,q,p,0,patch)
    output=d1.xor(out,delta)
    if low>>S:
        tail=y>>S;k=((tail+1)&-(tail+1)).bit_length()-1
        z,o=const_pair(d1);extra=interval(d1,ell,S,S+k+1,z,o)
        output=d1.xor(output,extra)
    return d1,output

def constant_word(N,ell,y):
    """For small integer y, literal bit table via one-hot ORs."""
    M=1<<ell
    assert 0<=y<1<<M
    d=DAG(N);z,o=const_pair(d);v=z
    while y:
        i=(y&-y).bit_length()-1
        v=d.bor(v,guard_eq(d,list(range(ell)),i,z,o));y&=y-1
    return d,d.band(v,o)

def unary_count(N,ell,length):
    assert 0<=length<=1<<ell
    d=DAG(N);z,o=const_pair(d);out=guard_lt(d,list(range(ell)),length,z,o)
    return d,d.band(out,o)

def divConst(d,bits,k,z,o):
    """Actual restoring division by fixed positive divisor; no oracle."""
    assert k>0
    rbits=k.bit_length()+1
    rem=[z]*rbits;quot=[z]*len(bits)
    for i in range(len(bits)-1,-1,-1):
        twice=[bits[i]]+rem[:-1]
        sub,ge=addConst(d,twice,(1<<rbits)-k,z,o)
        quot[i]=ge
        rem=[choose(d,ge,a,b) for a,b in zip(sub,twice)]
    return quot,rem

def padded_code_table(src,out,G,ell,q,b):
    """Actual code integer as table, not the underlying C output.
    Irregular compact prefix and ≤3 odd-pad bridge rows use D2634;
    remaining identity rows reconstructed by literal address division.
    """
    assert src.n>=ell
    assert out==src.n+len(src.rows)-1 and G-len(src.rows)>=2
    padsrc=src.clone();remain=G-len(src.rows);prefix_rows=len(src.rows)
    # Same exact padding as D2634.
    if remain%2:
        na=padsrc.neg(out);one=padsrc.nand(out,na);out=padsrc.nand(na,one)
        remain-=3;prefix_rows+=3
    for _ in range(remain//2):out=padsrc.neg(padsrc.neg(out))
    code=padsrc.pack(G);w=(src.n+G).bit_length();physical_len=2*w*G
    S=1<<q;prefix_len=2*w*prefix_rows
    assert physical_len<=1<<ell and prefix_len<=S
    d=DAG(src.n);low=correction(d,ell,q,b,0,code&((1<<prefix_len)-1))
    z,o=const_pair(d);addr=list(range(ell))
    quot,rem=divConst(d,addr,w,z,o)
    row=quot[1:]+[z]
    parent,_=addConst(d,row,src.n-1,z,o)
    v=z
    for j in range(w):
        v=d.bor(v,d.band(guard_eq(d,rem,j,z,o),parent[j] if j<len(parent) else z))
    lo=d.neg(guard_lt(d,addr,prefix_len,z,o));hi=guard_lt(d,addr,physical_len,z,o)
    tail=d.band(v,d.band(lo,hi))
    result=d.bor(low,tail)
    return d,result,code,prefix_rows
