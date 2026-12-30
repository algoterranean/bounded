"""Actual finite-generated divisibility spectrum SAT→ST, polynomials paid."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3201_C3208/D3202'))
import parity3202 as Prior
Q=Prior.Q;ST=Q.ST;N=Q.N;Raw=Q.Raw;DAG=Q.DAG;mulfield=Prior.mulfield

def mod(a,f):
    while a and a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
    return a
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def irreducible(f):
    if type(f)is not int or f<3 or f&1==0:return False
    d=f.bit_length()-1;mul=mulfield(f);x=mod(2,f);u=x
    # reducible polynomial always has a proper irreducible factor deg<=d/2
    # (including repeated factors), detected at its degree by gcd.
    for j in range(1,d+1):
        u=mul(u,u)
        if j<=d//2 and gcd(f,u^x)!=1:return False
    return u==x

def build(raw,fs):
    if not fs or len(set(fs))!=len(fs)or any(f.bit_length()<=2 or not irreducible(f)for f in fs):raise ValueError('irreducible generators')
    F=Raw.parse_raw(tuple(raw)+(1,));n=max((abs(l)for c in F for l in c),default=0)
    D=DAG(n);t=D.t;factors=[]
    for f in fs:
        h=D.one
        for j in range(f.bit_length()-2,-1,-1):
            h=D.gate('mul',h,t)
            if (f>>j)&1:h=D.gate('add',h,D.one)
        factors.append(h)
    h=factors[0]
    for x in factors[1:]:h=D.gate('mul',h,x)
    gh=len(D.gates)-2
    def guard(y):
        z=D.gate('mul',y,D.one);D.eqs.append(('const',z,0,None))
    for c in F:
        p=D.one
        for l in sorted(c):
            x=abs(l)-1
            lit=D.gate('add',D.one,x)if l>0 else x
            p=D.gate('mul',p,lit)
        guard(D.gate('mul',h,p))
    for x in range(n):
        w=D.gate('add',D.gate('mul',x,x),x)
        guard(D.gate('mul',h,w))
    return F,D,gh

def peval(f,x,mul):
    y=1
    for j in range(f.bit_length()-2,-1,-1):y=mul(y,x)^((f>>j)&1)
    return y

def heval(fs,x,mul):
    y=1
    for f in fs:y=mul(y,peval(f,x,mul))
    return y

def encode(w,d):
    assert all(type(x)is int and 0<=x<1<<d for x in w)
    return bytes((b>>j)&1 for b in w for j in range(d))+bytes([1])
def check_wire(R,wire,f):
    d=f.bit_length()-1
    if not irreducible(f)or len(wire)!=d*R.k*sum(R.dim)+1 or wire[-1]!=1 or any(b not in (0,1)for b in wire):return False
    w=[sum(wire[i+j]<<j for j in range(d))for i in range(0,len(wire)-1,d)]
    return R.check_witness(w,mulfield(f))

def supplied(R,D,f):
    mul=mulfield(f);t=2 # root X in GF2[X]/f, no enumeration
    s,ok=Q.evaluate(D,[0]*D.n,t,mul);assert ok
    return encode(R.witness(s,mul),f.bit_length()-1)
