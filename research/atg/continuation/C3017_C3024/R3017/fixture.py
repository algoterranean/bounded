"""Actual correlated cover/RUP proofs; exponential-global format substitution."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2865_C2872/R2865'),str(R/'C2537_C2544/R2537'),str(R/'C2537_C2544/D2538'),str(R/'C2001_C2008/G2004')]
import menu as M
import native_prefix as P
import ef_signed as E
import packed_q as Q
N=Q.N
cl=M.cl
def bits(x,k):return tuple(bool(x>>i&1) for i in range(k))
class PureRUP(P.ER):
    def __init__(self,cnf,nvars):
        self.n=nvars;self.input_n=nvars
        self.cnf=[tuple(sorted(set(c),key=lambda x:(abs(x),x))) for c in cnf]
        self.db=[];self.occ=defaultdict(list);self.units=[];self.idx={}
        self.rec=[];self.gates={};self.stats=defaultdict(int)
        for c in self.cnf:self.add(c)
def lits(c):return sorted(v+1 if b else -v-1 for v,b in c)
def cllit(xs):return cl((abs(t)-1,t>0) for t in xs)
def fixture(K):
    A=[cl((4+j,True) for j in range(K))]+[cl([(4+i,False),(4+j,False)]) for i,j in combinations(range(K),2)]
    F=[cl((i,not b) for i,b in enumerate(bits(a,4))) for a in range(16) if a not in (1,3,5,15)]
    for c in A:
        for b in (False,True):F.append(c|cl((j,b) for j in (1,2,3)))
    G=[cl([(0,True)])]+[cl([(1,b),(j,not b)]) for b in (False,True) for j in (2,3)]
    return F,G,A
def cert(H,rup):
    rec,end=P.expand(rup,rup.idx[()])
    raw=P.raw([sorted(c) for c in H]);er=P.encode_proof(rec,end)
    assert P.check_er_native(raw,er);ef=E.convert(raw,er)
    assert E.check_ef(raw,ef) and not E.check_ef(raw,ef[:-1])
    pi=[('ax',i,c) for i,c in enumerate(H)];mp=list(range(len(H)))
    for rec0 in rec:
        if rec0[0]=='w':
            _,a,c=rec0;assert pi[mp[a]][-1]<=cllit(c);mp.append(mp[a]);continue
        assert rec0[0]=='s',rec0
        _,a,b,x,c=rec0;A,B=mp[a],mp[b];v=abs(x)-1
        if x<0:A,B=B,A
        ca,cb=pi[A][-1],pi[B][-1]
        if (v,True) not in ca:idx=A
        elif (v,False) not in cb:idx=B
        else:idx=len(pi);pi.append(('r',A,B,v,M.res(ca,cb,v)))
        assert pi[idx][-1]<=cllit(c);mp.append(idx)
    pi=pi[:mp[end]+1];M.verify(H,pi)
    return pi,len(rec),len(er),len(ef)
def twin(F,G,K,i):
    n=4+K;shift=lambda v:v if v<4 else v+n
    H=F+[cl((shift(v),b) for v,b in c) for c in F]+G
    H += [cl([(4+i,True)]),cl([(shift(4+i),True)])]
    sel={}
    for j in range(K):
        v=4+j
        for b in (False,True):
            s=2*n+len(sel);sel[v,b]=s
            H += [cl([(s,False),(v,b)]),cl([(s,False),(shift(v),not b)])]
    H.append(cl((s,True) for s in sel.values()))
    rp=PureRUP([lits(c) for c in H],2*n+len(sel))
    for copy in range(2):
        for j in range(K):
            if j==i:continue
            z=4+j+(n if copy else 0)+1
            rp.rup((2,-z));rp.rup((-2,-z));rp.rup((-z,))
    rp.rup(())
    pi,er,eb,ef=cert(H,rp)
    return H,sel,pi,(er,eb,ef)
# Actual global selector substitution after visible a=1; no proof
# generated for this hard format. Compare literal set to functional PHP.
def substitution(K):
    F,G,A=fixture(K);n=4+K;m=K+1
    move=lambda i,v: v if v<4 else v+i*n
    H=[cl((move(i,v),b) for v,b in c) for i in range(m) for c in F]+G
    alias={}
    for i,j in combinations(range(m),2):
        sels=[]
        for v in range(4,n):
            for b in (False,True):
                s=m*n+len(alias);alias[s]=move(i,v) if b else None
                sels.append((s,True))
                H += [cl([(s,False),(move(i,v),b)]),cl([(s,False),(move(j,v),not b)])]
        H.append(cl(sels))
    def sub(c):
        out=set()
        for v,b in c:
            val=None
            if v<4: val=bits(1,4)[v]
            elif v in alias:
                if alias[v] is None:val=False
                else:v=alias[v]
            if val is not None:
                if val==b:return None
                continue
            if (v,not b) in out:return None
            out.add((v,b))
        return cl(out)
    got={r for c in H if (r:=sub(c)) is not None}
    expected={cl((move(i,v),b) for v,b in c) for i in range(m) for c in A}
    expected|={cl([(move(i,v),False),(move(j,v),False)]) for i,j in combinations(range(m),2) for v in range(4,n)}
    assert got==expected
    return len(H),len(got)
tot=[0,0,0];checks=rows=packets=rawchecks=0
for K in (2,3,4):
    F,G,A=fixture(K);n=4+K
    # Actual visible cover. F+visible+all z_i false impossible.
    C=F+G+[cl([(4+j,False)]) for j in range(K)]
    rp=PureRUP([lits(c) for c in C],n)
    rp.rup((2,));rp.rup((-2,));rp.rup(())
    _,er,eb,ef=cert(C,rp);tot=[x+y for x,y in zip(tot,(er,eb,ef))]
    Hdata=[]
    for i in range(K):
        H,sel,pi,cnt=twin(F,G,K,i)
        Hdata.append((H,sel,pi));tot=[x+y for x,y in zip(tot,cnt)]
    raw=N.encode_formula([sorted(c) for c in F])
    for a in (1,3,5,15):
        allw=[bits(a,4)+w for w in product((False,True),repeat=K)]
        sats={w for w in allw if N.raw_verify(raw,w)}
        rawchecks+=len(allw)
        assert len(sats)==(K if a in (1,15) else 2**K)
        if a not in (1,15):continue
        lifts=set()
        for i,(H,sel,pi) in enumerate(Hdata):
            out=[]
            for j in range(K):
                env=dict(zip(range(4),bits(a,4)))|{s:s==sel[4+j,False] for s in sel.values()}
                h1,p1=M.restrict(H,pi,env);bad,_=M.empty_side(h1,p1,n,2)
                out.append(not bool(bad));checks+=1;rows+=len(p1)
            w=bits(a,4)+tuple(out);assert N.raw_verify(raw,w);lifts.add(w)
        assert lifts==sats
        code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5);q,T=N.parse(code,5)
        m=N.Machine(raw,5,q,lambda s,a,b:T[N.scan_index(s,a,b)]);H=[Q.snap(m)]
        m.step();H.append(Q.snap(m))
        for w in lifts:
            rec=Q.build(code,raw,H,1,w);assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,T));packets+=1
    print('K',K,'local certificates',K+1,'global raw clauses / functional PHP clauses',substitution(K))
print('native ER records/bits/EF bits',tot,'actual Val',rawchecks,'private bit recoveries',checks,'restricted rows',rows,'actual Q',packets)
