"""Actual guarded three-copy bounded multiplicity proof and prefix extraction.
RUP construction, pure resolution normalization, tagged empty residual check."""
from pathlib import Path
from itertools import product,combinations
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
# a width4. Private u,v,w where w=u xor v; visible a forces u=0
# using opposite v clauses, so impossible u=1 prefixes can need
# actual inference while v remains unset.
F=[cl((i,not b) for i,b in enumerate(bits(a,4))) for a in range(16) if a not in (1,3,5,15)]
for val in (False,True):
    for s in (False,True):
        F.append(cl([(1,val),(2,val),(3,val),(4,False),(5,s)]))
for u,v in product((False,True),repeat=2):
    F.append(cl([(4,not u),(5,not v),(6,u^v)]))
raw=N.encode_formula([sorted(c) for c in F])
K=2;n=7;q=K+1
priv=(4,6,5) # prefix order u,w,v, forcing derived contradictions
move=lambda i,v: v if v<4 else v+i*n
H=[cl((move(i,v),b) for v,b in c) for i in range(q) for c in F]
H+= [cl((i,not b) for i,b in enumerate(bits(a,4))) for a in range(16) if a not in (1,15)]
slots={}
for i,j in combinations(range(q),2):
    L=[]
    for v in priv:
        for b in (False,True):
            s=q*n+len(slots);slots[i,j,v,b]=s;L.append((s,True))
            H += [cl([(s,False),(move(i,v),b)]),cl([(s,False),(move(j,v),not b)])]
    H.append(cl(L))
toint=lambda c:tuple(sorted(v+1 if b else -v-1 for v,b in c))
from collections import defaultdict
class PureRUP(P.ER):
    def __init__(self,cnf,nvars):
        self.n=nvars;self.input_n=nvars
        self.cnf=[tuple(sorted(set(c),key=lambda x:(abs(x),x))) for c in cnf]
        self.db=[];self.occ=defaultdict(list);self.units=[];self.idx={}
        self.rec=[];self.gates={};self.stats=defaultdict(int)
        for c in self.cnf:self.add(c)
h_int=list(map(toint,H));RUP=PureRUP(h_int,q*n+len(slots))
def lit(i,v,pos=True):return (move(i,v)+1)*(1 if pos else -1)
# Guard clauses for visible a imply a1=a2=a3, but no initial unit.
# Use local RUP: first derive u=false by pinning a1 either way.
# Direct guard forbidden rows yield these short consequences via
# resolution DP on the four a bits, then ordinary RUP.
for i,v in ((1,2),(1,3)):
    for b in (False,True):
        # Implication a1=b -> a_v=b. Derive by splitting remaining
        # shared bits (fixed forbidden row clauses), then combining.
        c=(-((i+1)*(1 if b else -1)),(v+1)*(1 if b else -1))
        fixed={i:b,v:not b}
        rem=[j for j in range(4) if j not in fixed]
        for x in (False,True):
            r=fixed|{rem[0]:x}
            d=tuple((j+1)*(1 if not b0 else -1) for j,b0 in sorted(r.items()))
            RUP.rup(d)
        RUP.rup(c)
for i in range(q):
    u,v,w=(lit(i,t) for t in (4,5,6))
    # Resolve the two v clauses for each all-equal a orientation,
    # then equality propagation yields each guarded u implication.
    RUP.rup((2,3,4,-u));RUP.rup((-2,-3,-4,-u))
    RUP.rup((2,-u));RUP.rup((-2,-u));RUP.rup((-u,))
    RUP.rup((-v,w));RUP.rup((v,-w))
for i,j in combinations(range(q),2):
    v1,v2=lit(i,5),lit(j,5)
    RUP.rup((v1,v2));RUP.rup((-v1,-v2))
# three pairwise distinct bits impossible
RUP.rup((lit(0,5),));RUP.rup(())
records,terminal=P.expand(RUP,RUP.idx[()])
rawH=P.raw([sorted(c) for c in H]);er=P.encode_proof(records,terminal)
assert P.check_er_native(rawH,er);ef=E.convert(rawH,er);assert E.check_ef(rawH,ef)
assert not E.check_ef(rawH,ef[:-1])
# Remove weakening by keeping a subclause. No extension/tautology in
# this proof. Align signed pivot orientation with ordinary DAG checker.
pi=[('ax',i,c) for i,c in enumerate(H)];mp=list(range(len(H)))
def cllit(xs):return cl((abs(t)-1,t>0) for t in xs)
for rec in records:
    if rec[0]=='w':
        _,a,c=rec;assert pi[mp[a]][-1]<=cllit(c);mp.append(mp[a]);continue
    assert rec[0]=='s',rec
    _,a,b,x,c=rec;A,B=mp[a],mp[b];v=abs(x)-1
    if x<0:A,B=B,A
    ca,cb=pi[A][-1],pi[B][-1]
    if (v,True) not in ca:idx=A
    elif (v,False) not in cb:idx=B
    else:
        idx=len(pi);pi.append(('r',A,B,v,M.res(ca,cb,v)))
    assert pi[idx][-1]<=cllit(c);mp.append(idx)
pi=pi[:mp[terminal]+1];M.verify(H,pi)
# Full prefix restriction with direct empty clause provenance. This is
# essential: a remaining empty input may belong to a NONFIRST copy.
def assign(c,r):
    if any(v in r and r[v]==b for v,b in c):return None
    return cl((v,b) for v,b in c if v not in r)
def prune(a,prefs):
    r=dict(zip(range(4),bits(a,4)))|{s:False for s in slots.values()}
    for i,p in enumerate(prefs):
        r.update((move(i,v),b) for v,b in zip(priv,p))
    for i,j in combinations(range(q),2):
        k=next(k for k in range(len(prefs[i])) if prefs[i][k]!=prefs[j][k])
        r[slots[i,j,priv[k],prefs[i][k]]]=True
    for idx,c in enumerate(H):
        if assign(c,r)==cl([]):
            assert idx<q*len(F)
            return idx//len(F),0,True
    H1,P1=M.restrict(H,pi,r)
    side,anc=M.empty_side(H1,P1,n,q)
    return side,len(P1),False
derived=direct=rows=val=packets=0
for a in (1,3,5,15):
    allw=[bits(a,4)+w for w in product((False,True),repeat=3)]
    sat=[w for w in allw if N.raw_verify(raw,w)];val+=len(allw)
    assert len(sat)==(2 if a in (1,15) else 4)
    if a not in (1,15):continue
    true={tuple(w[i] for i in priv) for w in sat}
    front=[()]
    for k in range(len(priv)):
        front=[p+(b,) for p in front for b in (False,True)]
        while len(front)>K:
            p=front[:q];side,num,empty=prune(a,p)
            bad=p[side];assert not any(w[:len(bad)]==bad for w in true)
            if empty:direct+=1
            else:derived+=1;rows+=num
            front.remove(bad)
        assert all(w[:k+1] in front for w in true)
    recovered=[]
    for p in front:
        w=list(bits(a,4))+[False]*3
        for v,b in zip(priv,p):w[v]=b
        if N.raw_verify(raw,w):recovered.append(tuple(w))
    assert set(recovered)==set(sat)
    code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5);qq,tab=N.parse(code,5)
    machine=N.Machine(raw,5,qq,lambda s,a,b:tab[N.scan_index(s,a,b)]);hist=[Q.snap(machine)]
    machine.step();hist.append(Q.snap(machine))
    for w in recovered:
        rec=Q.build(code,raw,hist,1,w)
        assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(qq,tab));packets+=1
print('shared triple proof actual ER records',len(records),'ER bits',len(er),'EF bits',len(ef),'pure resolution DAG',len(pi))
print('actual Val',val,'derived prunes',derived,'direct tagged empty prunes',direct,'restricted rows',rows,'all recovered actual Q',packets,'hidden split 4 completions each')
assert derived>0 and direct>0
