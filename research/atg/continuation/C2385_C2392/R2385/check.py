"""Independent literal historical decision-prefix verifier skeleton and fixed-block CNF.
Executable specialization: table rows independent of WORK scan tuple; all 4 input
symbols/state actual transition rows supported. Unknown trace never enumerated
or executed by compiler. Independent physical Machine constructs fixture traces.
"""
from pathlib import Path
from itertools import product
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P

# Source physical snapshots and packed prefix (no final-terminal condition,
# after genuine terminal freeze; rank + exact standard onehot/trit layout).
def packprefix(q,F,T,rows):
    w=bytearray()
    for i in range(q+2):w.extend(N.bits(i,N.width(q)))
    for t,s,h,H,C in rows:
        w.extend(P.hot(q+2,s));w.extend(P.hot(len(F)+2,h))
        for j in H:w.extend(P.hot(T+1,j))
        for c in C:
            d=dict(c)
            for j in range(T+1):w.extend(N.bits(d.get(j,0),2))
    return Q.mark(w)
def actual_prefix(E,F,T):
    q,rs=N.parse(E,5)
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    for i in range(1,T+1):
        M.step();snap=P.snap(M);rows.append((i,*snap[1:]))
    return packprefix(q,F,T,rows)
def checkprefix(E,F,T,w):
    q,rs=N.parse(E,5);raw=Q.unmark(w);n=len(F)
    if raw is None or len(w)!=P.shape(q,n,T):return False
    pos=0
    def take(k):
        nonlocal pos
        z=raw[pos:pos+k];pos+=k;return z
    for i in range(q+2):
        if tuple(take(N.width(q)))!=N.bits(i,N.width(q)):return False
    prev=None
    for t in range(T+1):
        s=P.unhot(take(q+2));h=P.unhot(take(n+2))
        H=tuple(P.unhot(take(T+1)) for _ in range(5))
        if s is None or h is None or None in H:return False
        C=[]
        for k in range(5):
            d=[]
            for j in range(T+1):
                x=P.val(take(2))
                if x==3:return False
                if x:d.append((j,x))
            C.append(tuple(d))
        row=t,s,h,H,tuple(C)
        if t==0 and row!=(0,0,0,(0,)*5,((),)*5):return False
        if prev is not None:
            _,ss,hh,HH,CC=prev
            if ss>=q: exp=(t,*prev[1:])
            else:
                ws=tuple(dict(CC[k]).get(HH[k],0) for k in range(5))
                rr=rs[N.scan_index(ss,N.read_input(F,hh),ws)]
                exp=P.step(prev,rr,F)
            if row!=exp:return False
        prev=row
    return pos==len(raw)

# CNF clause gate construction. Output variables are dense in a known
# fixed-shape address order (all loop cardinalities determined by q,n,T).
# Every OR/AND is a prefix chain. Record operation separately for witness lift.
class Compiler:
    def __init__(self,W):
        self.W=W;self.V=W+1;self.clauses=[];self.gates=[]
    def new(self,op,args):
        z=self.V;self.V+=1;self.gates.append((z,op,tuple(args)));return z
    def unit(self,i,b):self.clauses.append([(i,b)])
    def imply(self,guard,i,b):self.clauses.append([(guard,0),(i,b)])
    def eq_guard(self,g,a,b):
        self.clauses += [[(g,0),(a,0),(b,1)],[(g,0),(a,1),(b,0)]]
    def neg(self,i):
        z=self.new('not',(i,));self.clauses += [[(i,1),(z,1)],[(i,0),(z,0)]];return z
    def binary(self,op,a,b):
        z=self.new(op,(a,b))
        if op=='and':
            self.clauses += [[(a,1),(z,0)],[(b,1),(z,0)],[(a,0),(b,0),(z,1)]]
        else:self.clauses += [[(a,0),(z,1)],[(b,0),(z,1)],[(a,1),(b,1),(z,0)]]
        return z
    def fold(self,op,args):
        # One fixed-length prefix per group, identity initial constant.
        a=self.new('const',(int(op=='and'),));self.unit(a,int(op=='and'))
        for b in args:a=self.binary(op,a,b)
        return a
    def onehot(self,ids):
        self.unit(self.fold('or',ids),1)
        for i,a in enumerate(ids):
            for b in ids[i+1:]:self.clauses.append([(a,0),(b,0)])
    def lift(self,w):
        assert len(w)==self.W
        a=[0]+list(w)
        for z,op,args in self.gates:
            assert z==len(a)
            if op=='const':v=args[0]
            elif op=='not':v=1-a[args[0]]
            elif op=='and':v=a[args[0]]&a[args[1]]
            else:v=a[args[0]]|a[args[1]]
            a.append(v)
        assert len(a)==self.V
        return Q.mark(a+[0]) # anchor V
    def extract(self,a):
        raw=Q.unmark(a)
        return bytearray(raw[1:1+self.W]) if raw is not None and len(raw)==self.V+1 else bytearray()
    def clause_ok(self,a):
        raw=Q.unmark(a)
        return raw is not None and len(raw)==self.V+1 and all(any(raw[i]==b for i,b in c) for c in self.clauses)
    def raw(self):
        # one clause per fixed block, tautological 8/11-token padding
        B=3*(self.V+3)+80
        TA=bytes([0,2,4,5,3,4,5,1]);TB=bytes([0,2,4,5,3,4,5,2,4,5,1])
        lut=[bytes(N.bits(t,3)) for t in range(8)]
        out=bytearray()
        for c in self.clauses+[[(self.V,1),(self.V,0)]]:
            ts=bytearray([0])
            for i,b in c:ts.extend([2 if b else 3]);ts.extend(bytes([4])*(i+1));ts.append(5)
            ts.append(1);r=B-len(ts);assert r>=77
            k=(3*r)%8;assert (r-11*k)%8==0
            ts.extend(TA*((r-11*k)//8));ts.extend(TB*k);assert len(ts)==B
            out.extend(b''.join(lut[t] for t in ts))
        return Q.mark(out)

def build(E,F,T,K=5):
    q,rs=N.parse(E,K);n=len(F)
    # Executable compact scan subclass: constant across work symbols.
    R={}
    for s in range(q):
        for a in range(4):
            r=rs[N.scan_index(s,a,(0,)*K)]
            assert all(rs[N.scan_index(s,a,w)]==r for w in product(range(3),repeat=K))
            R[s,a]=r
    W=(q+2)*N.width(q)+(T+1)*(q+2+n+2+(3*K+(2 if K==2 else 0))*(T+1))+1;C=Compiler(W);pos=1
    for i in range(q+2):
        for b in N.bits(i,N.width(q)):C.unit(pos,b);pos+=1
    rows=[]
    def take(k):
        nonlocal pos
        z=list(range(pos,pos+k));pos+=k;return z
    for t in range(T+1):
        st=take(q+2);ih=take(n+2);H=[take(T+1) for _ in range(K)]
        cells=[[take(2) for _ in range(T+1)] for _ in range(K)]
        OL=take(T+1) if K==2 else [];OB=take(T+1) if K==2 else []
        for hot in [st,ih]+H+([OL] if K==2 else []):C.onehot(hot)
        if K==2:
            for l,g in enumerate(OL):
                for j in range(l,T+1):C.imply(g,OB[j],0)
        for tape in cells:
            for x,y in tape:C.clauses.append([(x,0),(y,0)])
        if t==0:
            for hot in [st,ih]+H+([OL] if K==2 else []):
                for i,v in enumerate(hot):C.unit(v,int(i==0))
            for tape in cells:
                for pair in tape:
                    for v in pair:C.unit(v,0)
            for v in OB:C.unit(v,0)
        rows.append((st,ih,H,cells,OL,OB))
    assert pos==W;C.unit(pos,1)
    for t in range(T):
        st,ih,H,cells,OL,OB=rows[t];st2,ih2,H2,cells2,OL2,OB2=rows[t+1]
        # Terminal freeze, directly guarded by genuine terminal state.
        for g in st[q:]:
            for a,b in zip(st+ih+sum(H,[])+sum((sum(tape,[]) for tape in cells),[])+OL+OB,
                           st2+ih2+sum(H2,[])+sum((sum(tape,[]) for tape in cells2),[])+OL2+OB2):
                C.eq_guard(g,a,b)
        # State and actual input head determine physical transition on this subclass.
        for s in range(q):
            for h in range(n+2):
                g=C.binary('and',st[s],ih[h]);r=R[s,N.read_input(F,h)]
                C.imply(g,st2[r.dest],1)
                j=min(n+1,max(0,h+r.actions[K]-1));C.imply(g,ih2[j],1)
                if K==2:
                    for l,o in enumerate(OL):
                        go=C.binary("and",g,o);write=r.actions[5];lp=l+int(write!=0)
                        if lp>T:C.imply(go,go,0)
                        else:C.imply(go,OL2[lp],1)
                        for jj in range(T+1):
                            if jj<l:C.eq_guard(go,OB[jj],OB2[jj])
                            elif jj==l and write:
                                C.imply(go,OB2[jj],int(write==2));C.imply(go,OB2[jj],int(write==2))
                            else:C.imply(go,OB2[jj],0);C.imply(go,OB2[jj],0)
                for k in range(K):
                    for j in range(T+1):
                        # Branch g plus one-hot work head selects actual move/write.
                        gh=C.binary('and',g,H[k][j])
                        jp=max(0,j+r.actions[K+1+k]-1)
                        # Out-of-range universally impossible in genuine t<T trace.
                        if jp>T:
                            # emit fixed number of clauses even when branch structurally impossible.
                            C.imply(gh,gh,0)
                        else:C.imply(gh,H2[k][jp],1)
                        for v,b in zip(cells2[k][j],N.bits(r.actions[k],2)):C.imply(gh,v,b)
                        # Outside the actual write cell, simply equal old bits.
                        for old,new in zip(cells[k][j],cells2[k][j]):
                            C.clauses += [[(g,0),(H[k][j],1),(old,0),(new,1)],
                                          [(g,0),(H[k][j],1),(old,1),(new,0)]]
    # four-literal change guard: split each via a fresh OR gate on first 2
    # literals; these two are ¬g and head. Fixed 4-arity positions are structural.
    base=C.clauses;C.clauses=[]
    for cl in base:
        if len(cl)==4:
            (g,ng),(h,ph),a,b=cl;assert ng==0 and ph==1
            ngv=C.neg(g);u=C.binary('or',ngv,h);C.clauses.append([(u,1),a,b])
        else:C.clauses.append(cl)
    assert all(len(c)<=3 for c in C.clauses)
    return C

def code(q,fn,K=5):
    rows=[]
    for s in range(q):
        for a in range(4):
            rows.extend([fn(s,a)]*(3**K))
    E=N.serialize(tuple(rows),q,K);assert N.parse(E,K)==(q,tuple(rows));return E
fixtures=[
 (code(1,lambda s,a:N.Row(0,(1,0,0,0,0,2,2,1,1,1,1))),(),0),
 (code(1,lambda s,a:N.Row(0,(1,0,0,0,0,2,2,1,1,1,1))),(),1),
 (code(1,lambda s,a:N.Row(2,(2,0,0,0,0,2,1,1,1,1,1))),(),2),
]
rng=Random(2385);nmut=0;physical=0;bits=0
for E,F,T in fixtures:
    C=build(E,F,T);w=actual_prefix(E,F,T);assert checkprefix(E,F,T,w)
    G=C.raw();a=C.lift(w)
    assert C.clause_ok(a) and Q.val(G,a) and C.extract(a)==w
    physical+=1;bits+=len(G)
    for i in range(len(w)):
        x=bytearray(w);x[i]^=1;A=C.lift(x)
        assert C.clause_ok(A)==checkprefix(E,F,T,x);nmut+=1
        # actual raw checker costs O(|G|): selected representative mutations.
        if i in (0,len(w)//2,len(w)-1):
            assert bool(Q.val(G,A))==checkprefix(E,F,T,x)
    print('actual prefix T',T,'packed trace bits',len(w),'variables',C.V+1,
          'fixed raw bits',len(G),'clauses',len(C.clauses)+1,flush=True)
print('actual fixed-block prefix lifts',physical,'raw bits',bits,'all packed one-bit mutations',nmut,flush=True)
# Actual search prefix physical fixture (two tapes, write-only output).
# The historical search layout has output length one-hot and zero-padded bits.
def actual_search_prefix(E,F,T):
    q,rs=N.parse(E,2);M=N.Machine(F,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    raw=bytearray()
    for i in range(q+2):raw.extend(N.bits(i,N.width(q)))
    for t in range(T+1):
        raw.extend(P.hot(q+2,M.s));raw.extend(P.hot(len(F)+2,M.h))
        for h in M.head:raw.extend(P.hot(T+1,h))
        for tape in M.tapes:
            for j in range(T+1):raw.extend(N.bits(tape.get(j,0),2))
        raw.extend(P.hot(T+1,len(M.out)));raw.extend(M.out);raw.extend([0]*(T+1-len(M.out)))
        M.step()
    return Q.mark(raw)
searchbits=searchm=0
for T,term in [(1,False),(2,True)]:
    E=code(1,lambda s,a:N.Row(1 if term else 0,(1,2,2,2,1,2 if a==0 else 1)),2)
    F=(0,);C=build(E,F,T,2);w=actual_search_prefix(E,F,T);G=C.raw();a=C.lift(w)
    assert C.clause_ok(a) and Q.val(G,a) and C.extract(a)==w
    for i in range(len(w)):
        x=bytearray(w);x[i]^=1;A=C.lift(x)
        assert C.clause_ok(A)==(x==w);searchm+=1
        if i in (0,len(w)//2,len(w)-1):assert not Q.val(G,A)
    searchbits+=len(G)
    print('actual search prefix T',T,'packed trace bits',len(w),'variables',C.V+1,'fixed raw bits',len(G),flush=True)
print('actual search prefix lifts',2,'raw bits',searchbits,'packed bit mutations',searchm)
