"""Explicit natural binary-paid dense fixed-field rank wire and unary transfer.

All functions are standard finite-word procedures. The binary rank witness
contains an actual term count <= min(k,a*b), not nominal k zero padding.
"""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3209_C3216/D3210'))
import spectrum3210 as S

def frame(fields):
    return tuple(b for f in fields for b in ((1,)*len(f)+(0,)+tuple(f)))
def mark(w):return tuple(w)+(1,)
def unmark(w):
    return tuple(w[:-1]) if w and w[-1]==1 and all(b in (0,1) for b in w) else None
def parseframes(w,n):
    if w is None:return None
    k=0;out=[]
    for _ in range(n):
        j=k
        while k<len(w) and w[k]==1:k+=1
        if k==len(w):return None
        l=k-j;k+=1
        if k+l>len(w):return None
        out.append(w[k:k+l]);k+=l
    return out if k==len(w) else None
def nb(n):return tuple(int(b) for b in bin(n)[2:])
def ni(bits):
    if not bits or (len(bits)>1 and bits[0]==0):return None
    n=0
    for b in bits:n=2*n+b
    return n
def bits(values,e):return tuple(v>>j&1 for v in values for j in range(e))
def vals(raw,e):
    if len(raw)%e:return None
    return tuple(sum(raw[i+j]<<j for j in range(e)) for i in range(0,len(raw),e))
def inputword(T,d,k,e,binary):
    return mark(frame([nb(x)for x in d]+[nb(k) if binary else (1,)*k,bits(T,e)]))
def parse_input(F,e,binary):
    fs=parseframes(unmark(F),5)
    if fs is None:return None
    d=tuple(ni(x) for x in fs[:3])
    if any(x is None or x<1 for x in d):return None
    # Product only bit-integer arithmetic before allocating field data.
    if not binary and not all(fs[3]):return None
    k=ni(fs[3]) if binary else len(fs[3])
    if k is None or d[0]*d[1]*d[2]*e!=len(fs[4]):return None
    return vals(fs[4],e),d,k
def witnessword(w,r,e,binary):
    return mark(frame([nb(r),bits(w,e)])) if binary else mark(bits(w,e))
def verify(F,w,f,binary):
    e=f.bit_length()-1
    parsed=parse_input(F,e,binary)
    wire=unmark(w)
    if parsed is None or wire is None:return False
    T,d,k=parsed; a,b,c=d
    if binary:
        rwire=parseframes(wire,2)
        if rwire is None:return False
        r=ni(rwire[0]);wire=rwire[1]
        if r is None or r>min(k,a*b):return False
    else:r=k
    if len(wire)!=e*r*(a+b+c):return False
    wv=vals(wire,e);mul=S.mulfield(f);L=a+b+c
    for i,j,h in product(range(a),range(b),range(c)):
        v=0
        for l in range(r):
            v^=mul(mul(wv[l*L+i],wv[l*L+a+j]),wv[l*L+a+b+h])
        if v!=T[(i*b+j)*c+h]:return False
    return True
def canonical(T,d):
    a,b,c=d;w=[]
    for i,j in product(range(a),range(b)):
        w.extend(int(z==i)for z in range(a))
        w.extend(int(z==j)for z in range(b))
        w.extend(T[(i*b+j)*c:(i*b+j+1)*c])
    return tuple(w)

def to_unary(F,e):
    parsed=parse_input(F,e,True)
    if parsed is None:return inputword((1,),(1,1,1),0,e,False)
    T,d,k=parsed
    return inputword(T,d,min(k,d[0]*d[1]),e,False)
def to_binary(F,e):
    parsed=parse_input(F,e,False)
    if parsed is None:return inputword((1,),(1,1,1),0,e,True)
    T,d,k=parsed;return inputword(T,d,k,e,True)
def bin_to_clamped(F,w,f):
    e=f.bit_length()-1
    if not verify(F,w,f,True):return ()
    T,d,k=parse_input(F,e,True);r=min(k,d[0]*d[1]);fw=parseframes(unmark(w),2)
    v=vals(fw[1],e);nr=ni(fw[0]);return witnessword(v+(0,)*(sum(d)*(r-nr)),r,e,False)
def clamped_to_bin(F,w,f):
    e=f.bit_length()-1
    if not verify(to_unary(F,e),w,f,False) or parse_input(F,e,True) is None:return ()
    T,d,k=parse_input(F,e,True);r=min(k,d[0]*d[1]);return witnessword(vals(unmark(w),e),r,e,True)
def unary_to_bin_w(F,w,f):
    e=f.bit_length()-1
    if not verify(F,w,f,False):return ()
    T,d,k=parse_input(F,e,False)
    if k>=d[0]*d[1]:return witnessword(canonical(T,d),d[0]*d[1],e,True)
    return witnessword(vals(unmark(w),e),k,e,True)
def bin_to_original_unary(F,w,f):
    e=f.bit_length()-1
    if not verify(to_binary(F,e),w,f,True) or parse_input(F,e,False) is None:return ()
    T,d,k=parse_input(F,e,False);fw=parseframes(unmark(w),2)
    v=vals(fw[1],e);r=ni(fw[0]);return witnessword(v+(0,)*(sum(d)*(k-r)),k,e,False)
