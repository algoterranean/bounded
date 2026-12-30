"""Actual finite native binary delay, public metadata (n,y), no preimage.
The host toy f below is only a finite functional calibration, not a
cryptographically hard function.
"""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2297_C2304/L2302'))
import portfolio as P
Q,N,Pack=P.Q,P.N,P.P
def make(n,y):
    y=tuple(y);assert n>0 and all(b in (0,1) for b in y)
    meta=(1,)*n+(0,)+y
    q=3*n+len(meta)
    def transition(s,w):
        a=w[0];v=list(w);m=1
        if s<n:
            j=s;v[0]=1
            if j<n-1:d=s+1;m=2
            else:d=n+n-1
        elif s<2*n:
            j=s-n
            if a==1:
                v[0]=2
                if j==n-1:d=n+n-1
                else:d=2*n+j+1;m=2
            elif a==2:
                v[0]=1
                if j==0:d=q+1
                else:d=n+j-1;m=0
            else:d=q+1
        elif s<3*n:
            j=s-2*n
            if j==n-1:d=n+n-1
            else:d=s+1;m=2
        else:
            d=q+1;v[0]=meta[s-3*n];v[4]=2
        return N.Row(d,tuple(v)+(1,m,1,1,1,1))
    rows=[]
    for s in range(q):
        r=tuple(transition(s,w) for w in product(range(3),repeat=5))
        rows.extend(r*4)
    rows=tuple(rows);E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    return E,(q,rows),Q.mark((1,)*(3*n+4))

def decode(E):
    ep=N.parse(E,5)
    if ep is None:return None
    q,rs=ep;bits=[]
    for s in range(q):
        row=rs[s*972]
        if row.actions[4]==2:bits.append(row.actions[0])
    if any(b not in (0,1) for b in bits) or 0 not in bits:return None
    n=bits.index(0)
    if n<=0:return None
    return n,tuple(bits[n+1:])

def phys(E,ep,u,F,full=True):
    raw=Q.unmark(F);assert raw is not None
    q,rs=ep;M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[Pack.snap(M)]
    while M.s<q:
        M.step();rows.append(Pack.snap(M));assert M.t<=3*q*(2**q)
    assert M.s==q+1
    if not full:return None,M.t
    z=Q.packet(Pack.build(E,raw,rows,len(Q.unmark(u)),None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep);return z,M.t

def toy(x):
    # Obviously invertible prefix XOR, illustrative circuit only.
    z=[];a=0
    for b in x:a^=b;z.append(a)
    return tuple(z)

def cnf(n,y):
    assert n==len(y)
    # First n variables x, next n actual prefix-XOR circuit values z.
    clauses=[((0,0),(n,1)),((0,1),(n,0))]
    for i in range(1,n):
        # forbid all inconsistent triples (x_i,z_(i-1),z_i)
        for a,b,c in product((0,1),repeat=3):
            if a^b!=c:clauses.append(((i,1-a),(n+i-1,1-b),(n+i,1-c)))
    clauses.extend(((n+i,b),) for i,b in enumerate(y))
    return P.enc(tuple(clauses))

def initial(E):
    a=decode(E)
    if a is None or len(a[1])!=a[0]:return P.enc((((0,1),),)),bytearray()
    n,y=a;return cnf(n,y),bytearray()

def late(E,z):
    # Actual source uses full explicit input length only as time fuel.
    F,_=initial(E);a=decode(E)
    if a is None or len(a[1])!=a[0]:return F,bytearray(),0
    n,y=a
    if len(z)<2**n:return F,bytearray(),0
    for j in range(2**n):
        x=N.bits(j,n)
        if toy(x)==y:
            w=tuple(x)+tuple(y);assert Q.val(F,Q.mark(w))
            return F,Q.mark(w),j+1
    return F,bytearray(),2**n
