"""Receipt-selected paid gates with actual historical raw Val and native ER.
No toy test asserts NP-machine, global safety, or unrestricted coverage."""
from pathlib import Path
import importlib.util,sys,itertools
C=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location("a2694",C/"C2689_C2696/A2694/controls.py")
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
P=A.prev;Q=A.Q;raw=P.raw;frame=A.frame;unframe=A.unframe
def num(n):return A.num(n)
def sl(v):assert v;return num(2*(abs(v)-1)+(v<0))
def ul(w):n=A.readnum(w);return (1 if n%2==0 else -1)*(n//2+1)
def width(F):return P.width(F)
class Circuit:
    def __init__(self,n):
        self.n=n;self.g=[]
    def nand(self,a,b):
        if min(abs(a),abs(b))<1 or max(abs(a),abs(b))>self.n+len(self.g):raise ValueError('illegal wire')
        self.g.append((a,b));return self.n+len(self.g)
    def AND(self,a,b):return -self.nand(a,b)
    def OR(self,a,b):return self.nand(-a,-b)
    def mux(self,s,a,b):return self.OR(self.AND(-s,a),self.AND(s,b))
    def const(self,v):
        p=self.nand(1,-1);return p if v else -p
    def any(self,ls):
        if not ls:return self.const(False)
        a=ls[0]
        for b in ls[1:]:a=self.OR(a,b)
        return a
    def extend(self,w):
        if len(w)!=self.n:raise ValueError('width')
        w=list(w)
        for a,b in self.g:
            w.append(int(not ((w[abs(a)-1]^(a<0)) and (w[abs(b)-1]^(b<0)))))
        return w
    def read(self,w,o):return [int(w[abs(v)-1]^(v<0)) for v in o]
    def graph(self):
        F=[]
        for j,(a,b) in enumerate(self.g):
            z=self.n+j+1;F += [[z,a],[z,b],[-z,-a,-b]]
        return F
def encodeCircuit(C,o):
    return frame([frame([frame([sl(a),sl(b)]) for a,b in C.g]),frame([sl(v) for v in o])])
def decodeCircuit(w,n,k):
    gs,os=unframe(w);C=Circuit(n)
    if n==0:raise ValueError('positive width required')
    for t in unframe(gs):
        a,b=unframe(t);C.nand(ul(a),ul(b))
    out=[ul(v) for v in unframe(os)]
    if len(out)!=k or any(abs(v)>n+len(C.g) for v in out):raise ValueError('out width')
    if encodeCircuit(C,out)!=w:raise ValueError('canonical')
    return C,out
def bad(F,anchor,desc):
    C,o=decodeCircuit(desc,width(F),width(anchor))
    # Add exact actual anchor clause truth wires, including signed outputs.
    cv=[C.any([o[abs(v)-1] if v>0 else -o[abs(v)-1] for v in c]) for c in anchor]
    C.cv=cv
    B=[list(c) for c in F]+C.graph()+[[-v for v in cv]]
    # Every input width paid in raw F and gate width paid in records.
    return C,o,raw(B)
def receipt(F,anchor,C,o):
    D=encodeCircuit(C,o);cc,oo,B=bad(F,anchor,D)
    R=P.RUP(B);R.split((),list(range(1,width(F)+1)));proof=R.finish()
    assert A.check_er_native(B,proof)
    return frame([[1],D,proof])
def R(F,anchor,wire):
    try:
        fs=P.ordered_parse(F)
        if raw(fs)!=F:return False
        tag,*fields=unframe(wire)
        if tag==bytes([0]):
            [proof]=fields;return A.check_er_native(F,proof)
        if tag!=bytes([1]):return False
        D,proof=fields
        return A.check_er_native(bad(fs,anchor,D)[2],proof)
    except (ValueError,TypeError,IndexError,AssertionError):return False
def extract(F,anchor,wire,w):
    assert R(F,anchor,wire) and Q.val(F,w)
    tag,D,p=unframe(wire)
    C,o=decodeCircuit(D,width(P.ordered_parse(F)),width(anchor))
    z=Q.mark(C.read(C.extend(list(w[:-1])),o))
    assert Q.val(raw(anchor),z)
    return z
def family(Fs):
    z=[[]]
    for f in reversed(Fs):
        k=max(width(f),width(z))+1
        z=[[k]+list(c) for c in f]+[[-k]+list(c) for c in z]+[[k,-k]]
    return z
def selected_lift(Fs,i,w):
    if len(Fs)==1:return list(w)
    def go(L,j,a):
        k=max(width(L[0]),width(family(L[1:])))
        b=go(L[1:],j-1,a) if j else list(a)
        return b+[0]*(k-len(b))+[int(bool(j))]
    return go(Fs,i,w)
# Genuine nontrivial DP eliminant: z=x∧y, eliminating z gives only
# tautological resolvents; compact input has 2 coordinates. Another
# source has x,y at positions 3,1 and unrelated second variable.
anchor=[[-3,1],[-3,2],[3,-1,-2]]
F0=[[1,-1],[2,-2]]
F1=[[1,-1],[2,-2],[3,-3]]
F2=[[1],[-1]] # absolute negative
Fs=[F0,F1,F2]
C0=Circuit(2);o0=[1,2,C0.AND(1,2)]
C1=Circuit(3);o1=[3,1,C1.AND(3,1)]
receipts=[];comparisons=0;lifts=0
for F,C,o in [(F0,C0,o0),(F1,C1,o1)]:
    c=receipt(F,anchor,C,o);assert R(raw(F),anchor,c);receipts.append(c)
    D=encodeCircuit(C,o);cc,oo,B=bad(F,anchor,D)
    for w in itertools.product((0,1),repeat=width(F)):
        z=cc.read(cc.extend(w),oo)
        assert bool(Q.val(B,Q.mark(cc.extend(w))))==bool(P.sat(F,w) and not P.sat(anchor,z));comparisons+=1
        if P.sat(F,w):assert Q.val(raw(anchor),extract(raw(F),anchor,c,Q.mark(w)));lifts+=1
# Actual whole historical selector residual; receipt-selected multiplexed
# decoder uses actual row-specific layout and gates, not fixed window.
G=family(Fs);M=Circuit(width(G));tmp=M.AND(1,2);tmp2=M.AND(3,1)
s0=width(G);s1=width(family(Fs[1:]))
out=[M.mux(s0,a,b) for a,b in zip([1,2,tmp],[3,1,tmp2])]
# If second-negative branch selected source contradiction; arbitrary output
# doesn't matter. The actual ER proof from assignment splitting pays all.
p=receipt(G,anchor,M,out);assert R(raw(G),anchor,p)
for i,F in enumerate(Fs[:2]):
    for w in itertools.product((0,1),repeat=width(F)):
        if not P.sat(F,w):continue
        z=selected_lift(Fs,i,w);assert Q.val(raw(G),Q.mark(z))
        assert Q.val(raw(anchor),extract(raw(G),anchor,p,Q.mark(z)));lifts+=1
# Global safety demonstrably false for this checker: hardcode an actual
# ambient anchor witness in an arbitrary receipt even with fixed taut F.
# Toy only; on a true hard anchor no fixed FP receipt producer can do
# this infinitely often.
J=[[1,-1]];K=Circuit(1);k=[K.const(v) for v in [1,1,1]]
forg=receipt(J,anchor,K,k);assert R(raw(J),anchor,forg)
assert Q.val(raw(anchor),extract(raw(J),anchor,forg,Q.mark([0])))
# Checker rejects changed circuit, wrong source, corrupted proof, invalid
# forward wire, malformed output count, broken nested frame.
tag,D,pr=unframe(receipts[0]);B,o=decodeCircuit(D,2,3)
bad_desc=encodeCircuit(B,[o[0],o[1],-o[2]])
badW=frame([tag,bad_desc,pr])
assert not R(raw(F0),anchor,badW)
assert not R(raw(F1),anchor,receipts[0])
assert not R(raw(F0),anchor,frame([tag,D,pr[:-1]]))
gs,os=unframe(D);rows=unframe(gs);rows[0]=frame([sl(99),sl(1)])
assert not R(raw(F0),anchor,frame([tag,frame([frame(rows),os]),pr]))
assert not R(raw(F0),anchor,frame([tag,frame([gs,frame(unframe(os)[:-1])]),pr]))
assert not R(raw(F0),anchor,receipts[0][:-1])
# Actual absolute native ER fallback.
S=P.RUP(raw(F2));r=S.finish();assert R(raw(F2),anchor,frame([[0],r]))
print('native signed NAND decoder proof receipts',len(receipts)+1,'single-source exact extension comparisons',comparisons,
      'actual Val witness transfers',lifts,'mixed native residual bits',len(raw(G)),'mixed receipt bits',len(p))
print('actual receipt-dependent hardcoded-anchor safety failure accepted',len(forg),
      'absolute ER fallback bits',len(r),'six corrupt or wrong decoder/source cases rejected')
# Explicit finite trial scan over actual original pack rows, preserving
# first-hit semantics and also checking every accepted negative stage.
# Hard-anchor fixture easy: scan should recover its real witness.
def pack(rows,c):return frame([frame([frame([raw(f),[b],w]) for f,b,w in rows]),c])
stage0=[(F0,1,Q.mark([0,0]))]
stage1=[(f,0,b'') for f in Fs]
pack0=pack(stage0,b'');pack1=pack(stage1,p)
def unpack_pack(w):
    body,c=unframe(w);rows=[]
    for row in unframe(body):
        f,b,a=unframe(row);assert len(b)==1;rows.append((f,b[0],a))
    return rows,c
def validated(stage,roster):
    rows,c=unpack_pack(stage)
    if [f for f,b,w in rows]!=[raw(f) for f in roster]:return None
    if any(b and not Q.val(f,w) for f,b,w in rows):return None
    negs=[P.ordered_parse(f) for f,b,w in rows if not b]
    if negs:
        U=negs[0] if len(negs)==1 else family(negs)
        if not R(raw(U),anchor,c):return None
    return rows,c,negs
stages=[validated(pack0,[F0]),validated(pack1,Fs)]
assert all(s is not None for s in stages)
def firsthit(F):
    for ii,s in enumerate(stages):
        rows,c,ns=s
        for j,(f,b,w) in enumerate(rows):
            if f==F:return ii,j,b
    return None
assert firsthit(raw(F0))==(0,0,1) and firsthit(raw(F1))==(1,1,0)
first=allc=0
for i,F in enumerate(Fs):
    for w in itertools.product((0,1),repeat=width(F)):
        if not P.sat(F,w):continue
        for si,(rows,c,ns) in enumerate(stages):
            for j,(f,b,a) in enumerate(rows):
                if f!=raw(F) or b:continue
                ni=sum(not row[1] for row in rows[:j])
                v=selected_lift(ns,ni,w);U=ns[0] if len(ns)==1 else family(ns)
                z=extract(raw(U),anchor,c,Q.mark(v))
                assert Q.val(raw(anchor),z);allc+=1
                if firsthit(f)==(si,j,b):first+=1
assert first==8 and allc==12
print('actual fixed-prefix trial scan recovered',allc,'anchor witnesses incl',first,
      'first-hit conflicts; marked first-hit masks later conflict')
# Uniform polynomial proof producer for actual source-dependent signed
# permutations, no assignment enumeration. Build each target clause
# truth indicator by RUP from its literal source clause and gate graph.
def signed_permutation_receipt(F,anchor,o):
    C=Circuit(width(F));D=encodeCircuit(C,o);cc,_,B=bad(F,anchor,D)
    P0=P.RUP(B)
    for v in cc.cv:P0.prove((v,))
    p=P0.finish();assert A.check_er_native(B,p)
    c=frame([[1],D,p]);assert R(raw(F),anchor,c)
    return c
import random
rr=random.Random(2718);proofbits=0;sourcebits=0;matches=0
for k in [7,12,19,32]:
    T=[[i,-(i%k+1)] for i in range(1,k+1)] # all-zero/all-one anchor easy
    q=list(range(1,k+1));rr.shuffle(q);o=[i if rr.randrange(2) else -i for i in q]
    F=[[o[abs(v)-1] if v>0 else -o[abs(v)-1] for v in cl] for cl in T]
    c=signed_permutation_receipt(F,T,o)
    # Actual source witness maps to true original anchor all-zero.
    w=[0]*k
    for v in o:w[abs(v)-1]=int(v<0)
    assert Q.val(raw(F),Q.mark(w));assert Q.val(raw(T),extract(raw(F),T,c,Q.mark(w)))
    proofbits+=len(c);sourcebits+=len(raw(F));matches+=len(T)
print('uniform polynomial clause-local RUP producer',4,'arbitrary signed source permutations',
      matches,'target clauses',sourcebits,'source bits',proofbits,'receipt bits; no assignment enumeration')
