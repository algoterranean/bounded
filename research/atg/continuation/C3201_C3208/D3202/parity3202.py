"""Actual split ST rank parity across all characteristic-two extensions."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3185_C3192/D3186'))
import invertible3186 as Q
ST=Q.ST;N=Q.N;Raw=Q.Raw;DAG=Q.DAG
def build(raw):
    F=Raw.parse_raw(tuple(raw)+(1,));n=max((abs(l)for c in F for l in c),default=0)
    D=DAG(n);t=D.t;h=D.gate('add',D.gate('add',D.gate('mul',t,t),t),D.one)
    def guard(y):
        z=D.gate('mul',y,D.one);D.eqs.append(('const',z,0,None))
    for c in F:
        p=D.one
        for l in sorted(c):
            x=abs(l)-1
            lit=D.gate('add',D.one,x) if l>0 else x
            p=D.gate('mul',p,lit)
        guard(D.gate('mul',h,p))
    # Guard all actual original input coordinates, including unused holes.
    for x in range(n):
        w=D.gate('add',D.gate('mul',x,x),x)
        guard(D.gate('mul',h,w))
    return F,D
def mulfield(f):
    def mul(a,b):
        z=0;n=1<<(f.bit_length()-1)
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&n:a^=f
        return z
    return mul
def roots(mul,q):
    return tuple(x for x in range(q)if mul(x,x)^x^1==0)
def irreducible_small(f):
    # GF(2)[X] monic trial factors <=degree/2.
    n=f.bit_length()-1
    for d in range(1,n//2+1):
        for g in range(1<<d,1<<(d+1)):
            t=f
            while t and t.bit_length()-1>=d:t^=g<<(t.bit_length()-1-d)
            if not t:return False
    return True
