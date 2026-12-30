from pathlib import Path
from itertools import product
import importlib.util,sys,contextlib,io
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("source1650",p)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(Q)
enc,parse,mark,verify=Q.enc,Q.parse,Q.mark,Q.verify
N=Q.N
runs=0
def histories(table,keys):
    global runs
    E,prior,q=Q.literal_lookup(tuple(table));decoded=N.parse(E,5)
    assert decoded and decoded[0]==q;rows=decoded[1]
    def trace(F):
        M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
        def snap():
            return (M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes),tuple(M.out),M.t)
        tr=[snap()];limit=len(F)+2
        while M.s<q and M.t<limit:
            M.step();tr.append(snap())
        assert M.s>=q and M.t<=limit and all(t[0]<q for t in tr[:-1])
        return (F,M.s==q,M.t,tuple(tr))
    H={}
    for F in keys:
        h=trace(F);assert h==trace(F);assert (h[1],h[2])==prior(F)
        H[F]=h;runs+=2
    return len(E),H
def reply(H,F,challenge,w):
    # Actual physical state trajectory and separate witness field; NOT packed Q serializer.
    return ((F,challenge),H[F],w)
def passes(r):
    (F,challenge),H,w=r
    assert H[0]==F
    return verify(F,w) if H[1] else not verify(F,challenge)
def projection(rows,keys):
    return {tuple(row[k] for k in sorted(keys)) for row in rows}
def combine(R,S):
    out=[]
    for a in R:
        for b in S:
            if all(a[k]==b[k] for k in a.keys()&b.keys()):
                out.append({**a,**b})
    return out
# Z1643 exact local core with same-width invalid opaque witness.
F=enc((((0,1),),));K=enc(tuple(parse(F))+(((0,0),(0,1)),))
bits1,H=histories(((K,0),),(F,K));assert H[F][1] and not H[K][1]
Q1=[];Q2=[]
for v in (mark((0,)),mark((1,))):
    old=reply(H,F,(),v)
    if passes(old):Q1.append({'old':old})
    candidate=v if verify(F,v) else ()
    later=reply(H,K,candidate,())
    if passes(later):Q2.append({'old':old,'later':later})
assert len(Q1)==len(Q2)==1
assert not projection(Q1,{'old'})&projection(Q2,{'old'})
assert projection([{'short':r['old'][:2]} for r in Q1],{'short'})==projection([{'short':r['old'][:2]} for r in Q2],{'short'})
assert not combine(Q1,Q2)
J=enc((((0,1),),((0,0),)));C=Q.A.clauses_int(parse(J));pi=Q.A.resprove(1,C);assert pi is not None and Q.A.check_er(1,C,pi)
# Three distinct reservoirs and two actual clause truth branch keys; safe code all YES.
def taut(n):return enc(tuple(((0,i%2),(0,1-i%2)) for i in range(n)))
RX,RY,RZ,KG=[taut(i) for i in range(1,5)]
KB=enc((((0,0),),((0,1),)))
keys=(RX,RY,RZ,KG,KB);assert len(set(keys))==5
bits2,H=histories(tuple((F,1) for F in keys),keys);assert all(h[1] for h in H.values())
res={'X':RX,'Y':RY,'Z':RZ}
pairchecks=0
def bag(u,v,pred):
    global pairchecks
    R=[]
    for x,y,s in product((0,1),repeat=3):
        ru=reply(H,res[u],(),mark((x,)));rv=reply(H,res[v],(),mark((y,)))
        assert passes(ru) and passes(rv)
        key=KG if pred(x,y) else KB
        r=reply(H,key,(),mark((s,)))
        assert passes(r)==pred(x,y);pairchecks+=1
        if passes(r):R.append({u:ru,v:rv,'P':r})
    return R
A=enc((((0,1),),));a=mark((1,));assert verify(A,a)
XY=bag('X','Y',lambda x,y:x==y)
YZ=bag('Y','Z',lambda y,z:y==z)
ZX=bag('Z','X',lambda z,x:z!=x)
assert len(XY)==len(YZ)==len(ZX)==4
for R,S in ((XY,YZ),(YZ,ZX),(ZX,XY)):
    sep=set(R[0])&set(S[0]);assert len(sep)==2 and 'P' in sep
    assert projection(R,sep)==projection(S,sep)
    assert len(projection(R,sep))==4 and len(combine(R,S))==4
# Positive root section from actual marked anchor: all three reservoir bit=1, good witness=0.
positive=combine(XY,YZ);assert len(positive)==4
wanted={'X':reply(H,RX,(),a),'Y':reply(H,RY,(),a),'Z':reply(H,RZ,(),a),'P':reply(H,KG,(),mark((0,)))}
assert wanted in positive and all(passes(v) for v in wanted.values())
# shared K_good is exact same complete b, not merely physical key
assert all(r['P'][0]==(KG,()) for r in XY+YZ+ZX)
# Different valid separate witnesses same b and same physical cannot be mixed.
assert XY[0]['P'][:2]==XY[1]['P'][:2] and XY[0]['P']!=XY[1]['P']
assert not combine([XY[0]],[XY[1]])
# Full cycle impossible despite separator support equalities.
assert not combine(positive,ZX)
cyc=enc((((0,0),(1,1)),((0,1),(1,0)),((1,0),(2,1)),((1,1),(2,0)),((2,1),(0,1)),((2,0),(0,0))))
assert not any(verify(cyc,mark(w)) for w in product((0,1),repeat=3))
CC=Q.A.clauses_int(parse(cyc));pc=Q.A.resprove(3,CC);assert pc is not None and Q.A.check_er(3,CC,pc)
print(f"literal native code bits {bits1+bits2}; actual full trajectory runs {runs}; Z1643 local rows 2, separator mismatch 1, false history-only match 1; pair actual source checks {pairchecks}; exact equal separator supports 3; pair partial joins 12; positive actual selected witness section 1; cyclic joint empty 1; checked reduced ER proofs 2 ({len(pi)}+{len(pc)} steps)")
