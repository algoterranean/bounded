"""Actual dead-gate legal NAND list with succinct NP latch payload."""
from pathlib import Path
import sys,ast,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
src=BASE/'C2673_C2680/D2674/controls.py'
names={'pack_bytes','physical_bytes'}
exec(compile(ast.Module(body=[n for n in ast.parse(src.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(src),'exec'),globals())

def val(F,x):return all(any(bool(x>>i&1)==p for i,p in C) for C in F)
def raw(N,G,n,s,F):
    K=1<<(s+1);R=(1<<n)*K;assert G>=R+3
    d=DAG(N)
    for j in range(G-3):
        x,jj=divmod(j,K)
        p=0 if j>=R else (3 if jj==K-1 else int(jj<1<<s and val(F,jj+(x<<s))))
        d.nand(0,p)
    a=d.neg(0);b=d.nand(0,a);d.neg(b)
    return d

def desc(N,G,ell,n,s,F):
    w=(N+G).bit_length();K=1<<(s+1);R=(1<<n)*K
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell));q,rem=divConst(d,addr,w,z,o);row=q[1:]+[z]
    a=row[:s];x=row[s+1:s+1+n];xy=a+x
    assert len(xy)==n+s
    sat=o
    for C in F:
        v=z
        for i,p in C:v=d.bor(v,xy[i] if p else d.neg(xy[i]))
        sat=d.band(sat,v)
    marker=guard_eq(d,row[:s+1],K-1,z,o)
    ordinary=d.band(d.neg(row[s]),sat)
    v=d.bor(d.band(marker,d.bor(guard_eq(d,rem,0,z,o),guard_eq(d,rem,1,z,o))),d.band(ordinary,guard_eq(d,rem,0,z,o)))
    out=d.band(v,d.band(q[0],guard_lt(d,row,R,z,o)))
    # Literal final 3 NAND rows, actual parents.
    for j,fields in enumerate([(0,0),(0,N+G-3),(N+G-2,N+G-2)],G-3):
        for t,p in enumerate(fields):
            for b in range(w):
                if p>>b&1:
                    exact=d.band(guard_eq(d,q,2*j+t,z,o),guard_eq(d,rem,b,z,o));out=d.bor(out,exact)
    return d,d.band(out,o)

def ev(d,j):
    wires=[(j>>i)&1 for i in range(d.n)]
    for a,b in d.rows:wires.append(1-wires[a]*wires[b])
    return wires[-1]

def latch_bytes(code,H):
    out=bytearray((2*H+7)//8);z=0
    for j in reversed(range(H)):
        b=(code[j>>3]>>(j&7))&1
        z=(0 if z//2 else 2+z%2) if b else (1 if z//2 else z%2)
        i=2*j;out[i>>3]|=z<<(i&7)
    return out

def bit(b,j):return b[j>>3]>>(j&7)&1 if 0<=j<8*len(b) else 0
rng=random.Random(2716);count=0
for n,s,N,G in [(2,2,16,64),(2,3,16,128),(3,3,32,256),(4,6,128,16384)]:
    ell=(N*G).bit_length()-1;w=(N+G).bit_length();H=2*w*G;K=1<<(s+1)
    # Small examples may exceed NG; use larger real physical address width.
    if 2*H>1<<ell:ell=(2*H-1).bit_length()
    assert N>=ell
    # x=0 unsat, x odd positive; random witness restriction in second clause.
    F=[[(s,True)],[(0,True),(1,False),(s+1,True)],[(s+n-1,True),(s,True)]]
    if s>2:F.extend([[(rng.randrange(s),rng.choice([False,True])) for _ in range(3)]])
    d=raw(N,G,n,s,F);C=pack_bytes(d);h=desc(N,G,ell,n,s,F);a,_=h;Y=latch_bytes(C,H)
    pts=list(range(1<<ell)) if ell<=12 else [0,1,H-1,H,H+1,*[rng.randrange(1<<ell) for _ in range(120)],*[2*w*K*x+w for x in range(1<<n)]]
    # Full table uses vectorized evaluation, avoiding repeated huge instances.
    if ell<=12:
        bits=reference_table(a,ell)
        assert bits==int.from_bytes(C,'little');count+=1<<ell
    else:
        for j in pts:assert ev(a,j)==bit(C,j);count+=1
        if G>=16384:assert len(a.rows)+2<=G and 2*H<=N*G
    for x in range(1<<n):
        expected=any(val(F,t+(x<<s)) for t in range(1<<s))
        j=2*w*K*x
        assert bit(Y,2*j)==expected and not bit(Y,2*j+1)
        assert physical_bytes(N,G,C,x)==0
    print('actual legal rows',G,'compact raw address gates',len(a.rows),'queries',1<<n,'accepting',sum(bit(Y,4*w*K*x) for x in range(1<<n)), 'physical bits',H, 'paid output bits',2*H,flush=True)
print('literal raw address checks',count)
