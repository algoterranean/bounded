"""G3004 actual raw root-color source, guarded odd-cycle and 3-copy proof."""
from pathlib import Path
import sys,itertools,collections,math
base=Path(__file__).resolve().parents[2]
p=base/'C3001_C3008/G3004/controls.py';ns={'__file__':str(p)}
exec(p.read_text().split('cnt=Counter()')[0],ns)
N,Q,build,lle,bip,lift=(ns[k] for k in ('N','Q','build','lle','bip','lift'))
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
import native_prefix as R
from er_charge import ER,canon
def signrows(h,V):
    L=h.bit_length();bits=lle(h-1,L);out=[]
    for v in range(V):
        s=2*L*v
        for j in range(1,L):
            out.extend([[(s,False),(s+j,False)],[(s,True),(s+j,bits[j])]])
    return out
def er(rows):
    cs=[canon([i+1 if b else -i-1 for i,b in c]) for c in rows]
    E=ER.__new__(ER);E.n=E.input_n=max(abs(i) for c in cs for i in c)
    E.cnf=cs;E.db=[];E.occ=collections.defaultdict(list);E.units=[];E.idx={};E.rec=[];E.stats=collections.defaultdict(int);E.gates={}
    for c in cs:E.add(c)
    return E
def signvar(h,v,off=0):return off+2*h.bit_length()*v+1
def edge_clauses(E,h,edges,off=0):
    for u,v in edges:
        a,b=signvar(h,u,off),signvar(h,v,off)
        E.rup((a,b));E.rup((-a,-b))
def emit(rows,E,end):
    rec,last=R.expand(E,end);proof=R.encode_proof(rec,last)
    raw=R.raw(rows)
    assert R.check_er_native(raw,proof) and not R.check_er_native(raw,proof[:-1])
    return len(raw),len(proof),len(rec),sum(r[0]=='s' for r in rec),sum(r[0]=='w' for r in rec)
h=15
V=3;edges=[(0,1),(1,2),(2,0)]
F,B=build(h,V,edges)
# Keep literal original raw rows (the original first metadata slot included).
header=[[(0,False),(0,True)]]
assert N.encode_formula(header+B.rows)==F
rows=header+B.rows+signrows(h,V)
E=er(rows);edge_clauses(E,h,edges);E.rup((1,));end=E.rup(())
print('full native triangle + visible guards raw/ER/records/resolution/weaken',emit(rows,E,end),flush=True)
# The actual original has a valid mixed-root assignment; the proof is
# guarded, NOT an UNSAT proof of F_N(G) itself.
w=lift(B,h,(1,4,14));assert N.raw_verify(F,w)
assert not N.raw_verify(N.encode_formula(rows),w)
print('actual full unguarded mixed-root Val passes; guarded Val fails',flush=True)
# Three copies of the exact edge/visibility subformula from a connected
# bipartite graph, with pairwise distinct ROOT LABEL projections.
# Omit arithmetic rows entirely (proof of weaker formula). Their original
# raw names are retained; any full-copy formula would merely add premises.
V=2;edges=[(0,1)]
F,B=build(h,V,edges);L=h.bit_length()
edge_rows=B.rows[-(4*L+1)*len(edges):]
block=edge_rows+signrows(h,V);width=B.n
rows=[]
for j in range(3):
    rows.extend([[(i+j*width,b) for i,b in c] for c in block])
n=3*width
pairs=list(itertools.combinations(range(3),2))
for a,b in pairs:
    diffs=[]
    for v in range(V):
        for j in range(L):
            x=a*width+2*L*v+j;y=b*width+2*L*v+j;z=n;n+=1;diffs.append(z)
            for av,bv in itertools.product((False,True),repeat=2):
                rows.append([(x,not av),(y,not bv),(z,av^bv)])
    rows.append([(z,True) for z in diffs])
E=er(rows)
for j in range(3):edge_clauses(E,h,edges,j*width)
for a,b in pairs:
    x,y=signvar(h,0,a*width),signvar(h,0,b*width)
    E.rup((x,y));E.rup((-x,-y))
E.rup((1,));end=E.rup(())
print('three projected visible copies raw/ER/records/resolution/weaken',emit(rows,E,end),flush=True)
# General nontrivial root extraction, including odd prime-power and mixed
# composite, and even moduli. No semiprime hypothesis in arithmetic law.
cnt=collections.Counter()
for N0 in range(3,300):
    for x in range(1,N0):
        if (x*x-1)%N0:continue
        cnt['root']+=1
        if x in (1,N0-1):continue
        d=math.gcd(x-1,N0);assert 1<d<N0 and N0%d==0
        cnt['factor']+=1
        if N0%2==0:cnt['even_factor']+=1
print(dict(cnt),flush=True)
