"""All-gate-live legal historical NAND chain and exact block query source."""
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
    R=1<<(n+s);assert G>=R+3
    d=DAG(N);v=0
    for j in range(G-3):v=d.nand(v,int(j<R and val(F,j)))
    a=d.neg(v);b=d.nand(v,a);d.neg(b)
    return d

def live_cone(d):
    reached=set();todo=[d.n+len(d.rows)-1]
    while todo:
        p=todo.pop()
        if p>=d.n and p not in reached:
            reached.add(p);todo.extend(d.rows[p-d.n])
    return reached

def desc(N,G,ell,n,s,F,suffix=None):
    w=(N+G).bit_length();R=1<<(n+s)
    if suffix is None:
        v=N+G-4;suffix=[(v,v),(v,N+G-3),(N+G-2,N+G-2)]
    cutoff=G-len(suffix)
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell));q,rem=divConst(d,addr,w,z,o);row=q[1:]+[z]
    a=row[:s];x=row[s:s+n];xy=a+x
    sat=o
    for C in F:
        v=z
        for i,p in C:v=d.bor(v,xy[i] if p else d.neg(xy[i]))
        sat=d.band(sat,v)
    # exact preceding parent N+row-1, except row0's primary parent0.
    left,_=addConst(d,row,N-1,z,o);left=left[:w]
    left_bit=z
    for k,p in enumerate(left):left_bit=d.bor(left_bit,d.band(p,guard_eq(d,rem,k,z,o)))
    left_bit=d.band(left_bit,d.neg(guard_eq(d,row,0,z,o)))
    left_bit=d.band(left_bit,d.band(d.neg(q[0]),guard_lt(d,row,cutoff,z,o)))
    right_bit=d.band(sat,d.band(q[0],d.band(guard_eq(d,rem,0,z,o),guard_lt(d,row,R,z,o))))
    out=d.bor(left_bit,right_bit)
    for j,fields in enumerate(suffix,cutoff):
        for t,p in enumerate(fields):
            for b in range(w):
                if p>>b&1:out=d.bor(out,d.band(guard_eq(d,q,2*j+t,z,o),guard_eq(d,rem,b,z,o)))
    return d,d.band(out,o)
def ev(d,j):
    wires=[(j>>i)&1 for i in range(d.n)]
    for a,b in d.rows:wires.append(1-wires[a]*wires[b])
    return wires[-1]
def bit(b,j):return b[j>>3]>>(j&7)&1 if 0<=j<8*len(b) else 0

def actual_table(C,w,K,G):
    # Actual formed liveCode outer update 2*z+scanState. Fast implementation
    # of same exact finite scan: only rows in requested interval can update.
    tags=[bit(C,w*(2*j+1)) for j in range(G)]
    Y=0
    for x in range(G):Y=2*Y+int(any(tags[x*K:min((x+1)*K,G)]))
    return Y,tags
rng=random.Random(2724);count=0;literal=0;queries=0
for n,s,N,G in [(2,2,16,64),(2,3,16,128),(3,3,32,256),(4,6,128,16384)]:
    ell=(N*G).bit_length()-1;w=(N+G).bit_length();H=2*w*G;K=1<<s
    if H>1<<ell:ell=(H-1).bit_length()
    assert N>=ell
    F=[[(s,True)],[(0,True),(1,False),(s+1,True)],[(s+n-1,True),(s,True)]]
    if s>2:F.extend([[(rng.randrange(s),rng.choice([False,True])) for _ in range(3)]])
    d=raw(N,G,n,s,F);C=pack_bytes(d);h=desc(N,G,ell,n,s,F);a,_=h;Y,tags=actual_table(C,w,K,G)
    assert len(live_cone(d))==G and Y.bit_length()<=G
    # Literal nested whole scan cross-check independently for small cases.
    if G<=256:
        y=0
        for x in range(G):
            r=0
            for j in range(G): r=1 if r else (bit(C,w*(2*j+1)) if x*K<=j<(x+1)*K else 0)
            y=2*y+r
        assert y==Y;literal+=G*G
    pts=[0,1,H-1,H,H+1,*[rng.randrange(1<<ell) for _ in range(120)],*[w*(2*K*x+1) for x in range(1<<n)]]
    if ell<=12:
        assert reference_table(a,ell)==int.from_bytes(C,'little');count+=1<<ell
    else:
        for j in pts:assert ev(a,j)==bit(C,j);count+=1
        if G>=16384:assert len(a.rows)+2<=G and H<=N*G
    for x in range(1<<n):
        expected=any(val(F,t+(x<<s)) for t in range(1<<s))
        assert bool(Y>>(G-1-x)&1)==expected
        assert physical_bytes(N,G,C,x)==0;queries+=1
    print('actual all-live rows',G,'raw compact address gates',len(a.rows),'input H',H,'output cap',G,'NP queries',1<<n,'accepting',sum(Y>>(G-1-x)&1 for x in range(1<<n)),flush=True)
print('literal raw addresses',count,'literal nested scan transistor transitions',literal,'NP queries',queries)

# Actual all-live splice: chain first, compact y circuit second, mask last.
# The four tail gates retain exact target function and syntactically use all.
def splice(N,G,n,s,F,orig):
    cutoff=G-len(orig.rows)-4; assert 1<<(n+s)<=cutoff
    d=DAG(N);v=0
    for j in range(cutoff):v=d.nand(v,int(j<1<<(n+s) and val(F,j)))
    def remap(p):return p if p<N else p+cutoff
    for a,b in orig.rows:d.nand(remap(a),remap(b))
    y=N+len(d.rows)-1;a=d.neg(v);b=d.nand(v,a);d.neg(d.nand(y,b))
    assert len(d.rows)==G
    return d,cutoff
N,G,n,s=128,16384,4,7;ell=(N*G).bit_length()-1;w=(N+G).bit_length();K=1<<s;H=2*w*G
F=[[(s,True)],[(1,False),(2,True),(s+1,True)],[(0,True),(s+2,True)]]
old=DAG(N);r=old.xor(0,1);old.nand(r,2) # y=neg((x0 xor x1) and x2), all gates live
assert len(live_cone(old))==len(old.rows)
d,cutoff=splice(N,G,n,s,F,old);C=pack_bytes(d);assert len(live_cone(d))==G
h,o=desc(N,G,ell,n,s,F,d.rows[cutoff:]);assert len(h.rows)+2<=G
Y,tags=actual_table(C,w,K,G)
for j in [0,H-1,H,H+1,*[2*w*(cutoff+i)+k for i in range(len(d.rows)-cutoff) for k in (0,w-1,w,2*w-1)],*[rng.randrange(1<<ell) for _ in range(60)]]:
    assert ev(h,j)==bit(C,j)
for x in range(1<<n):
    assert physical_bytes(N,G,C,x)==ev(old,x)
    assert bool(Y>>(G-1-x)&1)==any(val(F,t+(x<<s)) for t in range(1<<s))
print('all-live actual splice preserves nonconstant y and hard-table reads',1<<n,'prefix gates',len(old.rows),'compact raw gates',len(h.rows),'all live',len(live_cone(d)))
