"""Actual marked CNF witness propagation over arbitrary opaque core constraints.
Only small finite controls; no assumption that ESNL can be implemented."""
from pathlib import Path
from itertools import product, combinations
import random, sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
def raw(F):return bytes(Q.mark(Q.N.encode_formula(F)))
def width(F):return max((i+1 for cl in F for i,b in cl),default=0)
def sat(F,w):return Q.val(raw(F),Q.mark(w))
def disj(F,G):
    k=max(width(F),width(G))
    return [[(k,1)]+list(cl) for cl in F]+[[(k,0)]+list(cl) for cl in G]+[[(k,1),(k,0)]]
def family(Fs):
    z=[[]]
    for f in reversed(Fs):z=disj(f,z)
    return z
def residual(Fs):return Fs[0] if len(Fs)==1 else family(Fs)
def lift_family(Fs,j,a):
    k=max(width(Fs[0]),width(family(Fs[1:])))
    b=lift_family(Fs[1:],j-1,a) if j else list(a)
    assert len(b)<=k
    return b+[0]*(k-len(b))+[int(j!=0)]
def project_family(Fs,a):
    assert Fs
    k=max(width(Fs[0]),width(family(Fs[1:])))
    if not a[k]: return 0,list(a[:width(Fs[0])])
    j,b=project_family(Fs[1:],a[:k]);return j+1,b
def ev(f,mask):
    if isinstance(f,int):return bool(mask[f])
    if f[0]=='and':return ev(f[1],mask) and ev(f[2],mask)
    return ev(f[1],mask) or ev(f[2],mask)
class Row:
    def __init__(self,anchors,f):
        self.anchors=anchors;self.f=f;self.d=len(anchors);self.F=[];self.off=[];self.ops=[];n=self.d
        for i,H in enumerate(anchors):
            self.off.append(n)
            for cl in H:self.F.append([(i,0)]+[(n+j,b) for j,b in cl])
            # Exact width of each unselected payload even if original uses zero variables.
            if width(H):self.F.append([(n+width(H)-1,0),(n+width(H)-1,1)])
            n+=width(H)
        self.n=n
        z=self.compile(f);self.F.append([(z,1)])
        # Ensure final width equals the paid explicit layout.
        self.F.append([(self.n-1,1),(self.n-1,0)])
    def compile(self,f):
        if isinstance(f,int):return f
        x=self.compile(f[1]);y=self.compile(f[2]);z=self.n;self.n+=1
        self.ops.append((z,x,y,f[0]))
        for a,b in product((0,1),repeat=2):
            val=(a&b) if f[0]=='and' else (a|b)
            self.F.append([(x,1-a),(y,1-b),(z,val)])
        return z
    def lift(self,known):
        a=[0]*self.n
        for i,w in known.items():
            assert sat(self.anchors[i],w);a[i]=1
            j=self.off[i];a[j:j+width(self.anchors[i])]=w
        assert ev(self.f,a[:self.d])
        for z,x,y,op in self.ops:a[z]=a[x]&a[y] if op=='and' else a[x]|a[y]
        assert sat(self.F,a)
        return a
    def project(self,a):
        assert sat(self.F,a);known={}
        for i,H in enumerate(self.anchors):
            if a[i]:
                j=self.off[i];w=list(a[j:j+width(H)]);assert sat(H,w);known[i]=w
        assert ev(self.f,a[:self.d])
        return known

# Opaque small core CNFs: distinct true and false constraints, one multiple-witness
# XOR, one unique satisfying assignment. The propagation algorithm itself does
# not enumerate anchor truth or search for witnesses.
A=[ [[(0,1),(1,1)],[(0,0),(1,0)]],
    [[(0,0)],[(0,1)]],
    [[(0,1)],[(1,0)]],
    [[(0,0),(1,1)],[(1,0),(0,1)]] ]
D=len(A)
truth={i:[list(w) for w in product((0,1),repeat=width(a)) if sat(a,w)] for i,a in enumerate(A)}
known_truth={i:vs[0] for i,vs in truth.items() if vs}
assert list(known_truth)==[0,2,3]
rnd=random.Random(2663)
def shape(depth):
    if depth==0 or rnd.randrange(3)==0:return rnd.randrange(D)
    return (rnd.choice(['and','or']),shape(depth-1),shape(depth-1))
forms=list(range(D))+[shape(4) for _ in range(36)]
rows=[Row(A,f) for f in forms]
queries=0;lifted=0;rawbits=0
for R in rows:
    rawbits+=len(raw(R.F))
    # Enumerate possible active anchor masks, not all gate assignments.
    for mask in product((0,1),repeat=D):
        ok=all(not a or bool(truth[i]) for i,a in enumerate(mask))
        if not(ok and ev(R.f,mask)):continue
        selected=[i for i,a in enumerate(mask) if a]
        for ws in product(*(truth[i] for i in selected)):
            P=dict(zip(selected,ws));w=R.lift(P);G=R.project(w)
            assert P==G;queries+=2;lifted+=1
# Simulate the abstract ESNL choice with a finite external truth oracle only for
# control. For each known K and each ambient-positive unmarked row, lift its
# actual witness into the literal historical residual and project it back.
steps=proj=stops=0;resbits=0
for rr in range(1,8):
    rs=rows[:rr]+rows[-5:]
    K={}
    for _ in range(D+1):
        marked=[i for i,R in enumerate(rs) if ev(R.f,[j in K for j in range(D)])]
        for i in marked:assert sat(rs[i].F,rs[i].lift(K));queries+=2
        U=[i for i in range(len(rs)) if i not in marked]
        if not U:stops+=1;break
        F=[rs[i].F for i in U];R=residual(F);resbits+=len(raw(R))
        live=[(j,i) for j,i in enumerate(U) if ev(rs[i].f,[k in known_truth for k in range(D)])]
        if not live:stops+=1;break # negative only verified by this finite ground-truth fixture
        for j,i in live:
            # Select a genuine source witness; for chosen path below use same known_truth.
            w=rs[i].lift(known_truth)
            v=w if len(F)==1 else lift_family(F,j,w)
            assert sat(R,v);queries+=1
            a,b=(0,v) if len(F)==1 else project_family(F,v)
            assert a==j and sat(F[a],b);queries+=1
            J=rs[i].project(b);assert set(J)-set(K);proj+=1
        # A minimal genuine active mask yields potentially one new anchor only.
        j,i=live[0]
        P=next(dict((a,known_truth[a]) for a in sub)
               for k in range(D+1) for sub in combinations(known_truth,k)
               if ev(rs[i].f,[a in sub for a in range(D)]))
        w=rs[i].lift(P);v=w if len(F)==1 else lift_family(F,j,w)
        a,b=(0,v) if len(F)==1 else project_family(F,v)
        J=rs[i].project(b);old=len(K);K.update(J)
        assert len(K)>old;steps+=1
    else:raise AssertionError("rank bound exceeded")
print("native rows",len(rows),"raw bits",rawbits,"genuine marked witness lift/project",lifted,
      "actual historical Val checks",queries)
print("literal selector residual projection controls",proj,"raw residual bits",resbits,
      "positive progress rounds",steps,"terminal fixture runs",stops,
      "rank",D)
