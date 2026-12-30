"""Adaptive raw-code-address oracle inlining over actual canonical NAND replies."""
from pathlib import Path
import sys,ast,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
src=BASE/'C2673_C2680/D2674/controls.py'
names={'pack_bytes','physical_bytes','padded'}
exec(compile(ast.Module(body=[n for n in ast.parse(src.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(src),'exec'),globals())

def only_pad(src,out,G):
    d=src.clone();missing=G-len(d.rows)
    if missing%2:
        a=d.neg(out);b=d.nand(out,a);out=d.nand(a,b);missing-=3
    for _ in range(missing//2):out=d.neg(d.neg(out))
    assert len(d.rows)==G and out==d.n+G-1
    return d

def address_compile(src,out,G,ell):
    N=src.n;w=(N+G).bit_length();H=2*w*G;assert H<=1<<ell
    pd,h,low=padded(src,out,G)
    assert h<=len(src.rows)+3
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell));q,rem=divConst(d,addr,w,z,o);row=q[1:]+[z]
    parent,_=addConst(d,row,N-1,z,o);v=z
    for j in range(w):v=d.bor(v,d.band(parent[j] if j<len(parent) else z,guard_eq(d,rem,j,z,o)))
    v=d.band(v,d.band(d.neg(guard_lt(d,addr,2*w*h,z,o)),guard_lt(d,addr,H,z,o)))
    # Exact balanced little-endian literal prefix mux: O(h*w) gates,
    # not one equality per bit. High address bits guard the whole prefix.
    P=2*w*h;q0=max(0,(P-1).bit_length());assert q0<=ell
    vals=[o if low>>j&1 else z for j in range(1<<q0)]
    for i in range(q0):
        memo={}
        outvals=[]
        for a,b in zip(vals[::2],vals[1::2]):
            if a==b:outvals.append(a);continue
            if (a,b) not in memo:memo[a,b]=choose(d,addr[i],b,a)
            outvals.append(memo[a,b])
        vals=outvals
    pre=d.band(vals[0],guard_lt(d,addr,1<<q0,z,o))
    v=d.bor(v,pre)
    v=d.band(v,o)
    return d,v,pd,h

def ev(d,x):
    ws=[(x>>i)&1 for i in range(d.n)]
    for a,b in d.rows:ws.append(1-ws[a]*ws[b])
    return ws[-1]
def rawbit(raw,j):return raw[j>>3]>>(j&7)&1 if j<8*len(raw) else 0

# Source DAG may use prior raw code bit oracles at addresses computed from
# earlier oracle answers. The access method is arbitrary ordinary circuit.
class QueryDAG:
    def __init__(self,N,ell,lookups):
        self.d=DAG(N);self.ell=ell;self.lookups=lookups;self.z,self.o=self.d.consts();self.calls=0
    def query(self,j,wires):
        t,o=self.lookups[j];assert len(wires)==self.ell
        self.calls+=1
        return copy_remap(self.d,t,wires+[self.z]*(self.d.n-self.ell),o)

def source1(N,ell):
    d=DAG(N);o=d.xor(0,1);o=d.nand(o,2);return d,o

def source2(N,ell,lookups):
    Q=QueryDAG(N,ell,lookups);d=Q.d;addr=list(range(ell))
    a=Q.query(0,addr)
    # Adaptive address: toggles low bits using first returned code bit.
    other=[d.xor(addr[0],a),d.xor(addr[1],a)]+addr[2:]
    b=Q.query(0,other)
    return d,d.xor(a,b),Q.calls

def source3(N,ell,lookups):
    Q=QueryDAG(N,ell,lookups);d=Q.d;addr=list(range(ell))
    a=Q.query(0,addr);other=[d.xor(addr[0],a)]+addr[1:]
    b=Q.query(1,other)
    # Later lookup may depend on prior answer; keep original address bits.
    return d,d.xor(b,a),Q.calls

def spec2(raw,x):
    a=rawbit(raw,x);b=rawbit(raw,x^(3 if a else 0));return a^b

def spec3(raw1,raw2,x):
    a=rawbit(raw1,x);b=rawbit(raw2,x^a);return a^b

rng=random.Random(2772)
for N,G in [(128,128**2),(512,512**2)]:
    ell=(N*G).bit_length()-1;H=2*(N+G).bit_length()*G
    d1,o1=source1(N,ell);t1,v1,p1,h1=address_compile(d1,o1,G,ell);raw1=pack_bytes(p1)
    d2,o2,q2=source2(N,ell,[(t1,v1)]);assert len(d2.rows)+2<=G
    p2,_,_=padded(d2,o2,G);raw2=pack_bytes(p2)
    pts=[0,1,2,H-1,H,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(12)]]
    for x in pts:
        assert ev(t1,x)==rawbit(raw1,x)
        assert physical_bytes(N,G,raw2,x)==spec2(raw1,x)
    print('same G actual adaptive round2',N,G,'raw lookup',len(t1.rows),'source gates',len(d2.rows),'queries',q2,'physical samples',len(pts),flush=True)
    # Round3 table may be too large at small N. Check larger or only compile
    # when paid previous raw lookup fits; actual program has no hidden reply.
    if N>=512:
        t2,v2,p2,h2=address_compile(d2,o2,G,ell);assert pack_bytes(p2)==raw2
        d3,o3,q3=source3(N,ell,[(t1,v1),(t2,v2)])
        print('round3 actual raw lookup2',len(t2.rows),'source3 gates',len(d3.rows),'budget',G,flush=True)
        assert len(d3.rows)+2<=G
        p3=only_pad(d3,o3,G);raw3=pack_bytes(p3)
        for x in pts:
            assert ev(t2,x)==rawbit(raw2,x)
            assert physical_bytes(N,G,raw3,x)==spec3(raw1,raw2,x)
        print('same G actual adaptive round3 paid',len(pts),'queries',q3,flush=True)
