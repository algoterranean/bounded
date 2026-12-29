"""Exact row-congruence/coset witness cover and actual universal raw Val count.

Boolean parser is unrolled token-by-token; no truth-table over all raw formulas.
Gate CNFs enforce unique auxiliary values.  The R1436 actual winning-source
section is conditional; these controls check its underlying actual raw relation.
"""
from pathlib import Path
from itertools import product
import sys,random
from collections import defaultdict
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N

class Circuit:
    def __init__(self,n): self.n=n; self.g=[]; self.clauses=[]
    def gate(self,ins,fn):
        o=self.n+len(self.g);self.g.append((tuple(ins),fn))
        for t in product((0,1),repeat=len(ins)):
            self.clauses.append(tuple((v,1-b) for v,b in zip(ins,t))+((o,int(fn(*t))),))
        return o
    def assignment(self,w):
        w=list(w)
        for ins,fn in self.g:w.append(int(fn(*(w[v] for v in ins))))
        return tuple(w)
    def emit(self,o):return N.encode_formula(tuple(self.clauses)+(((o,1),),))
    def and_(self,*xs):return self.gate(xs,lambda *x:all(x)) if len(xs)!=1 else xs[0]
    def or_(self,xs):
        if not xs:return self.gate((),lambda:False)
        while len(xs)>1:
            xs=[self.gate(tuple(xs[j:j+3]),lambda *x:any(x)) if len(xs[j:j+3])>1 else xs[j] for j in range(0,len(xs),3)]
        return xs[0]
def bits(n,i):return tuple((i>>j)&1 for j in range(n))
def intbits(x):return sum(b<<i for i,b in enumerate(x))
def B(t,i,j):return int(i!=j) if t or (i<3 and j<3) else int(i==j and i>=3)

def parser(T,m):
    # Marked words have fixed payload lengths 3T and m; high marker is
    # externally supplied. Empty formula requires empty assignment.
    c=Circuit(3*T+m+6)
    init=c.gate((),lambda:True)
    # state: mode, hit, seenMax, sign, unary-name-run
    states={('out',0,0,0,0):init}
    for k in range(T):
        flags=[c.gate((3*k,3*k+1,3*k+2),lambda a,b,d,v=t:4*a+2*b+d==v) for t in range(6)]
        nxt=defaultdict(list)
        def emit(state,g,t,extra=None):
            ins=(g,flags[t]) if extra is None else (g,flags[t],extra)
            nxt[state].append(c.and_(*ins))
        for (mode,hit,seen,sg,run),g in states.items():
            if mode=='out':
                emit(('in',0,seen,0,0),g,0)
            elif mode=='in':
                if hit:emit(('out',0,seen,0,0),g,1)
                emit(('name',hit,seen,1,0),g,2)
                emit(('name',hit,seen,0,0),g,3)
            else:
                if run<m:emit(('name',hit,seen,sg,run+1),g,4)
                if 1<=run<=m:
                    new_seen=int(bool(seen or run==m))
                    if hit:emit(('in',1,new_seen,0,0),g,5)
                    else:
                        w=3*T+run-1
                        yes=c.gate((w,),lambda b,sg=sg:b==sg)
                        no=c.gate((w,),lambda b,sg=sg:b!=sg)
                        emit(('in',1,new_seen,0,0),g,5,yes)
                        emit(('in',0,new_seen,0,0),g,5,no)
        states={st:c.or_(gs) for st,gs in nxt.items()}
    valid=c.or_([g for (mode,hit,seen,sg,run),g in states.items() if mode=='out' and ((m==0 and seen==0) or (m>0 and seen==1))])
    x=tuple(range(3*T+m,3*T+m+3));y=tuple(range(3*T+m+3,3*T+m+6))
    o=c.gate((valid,)+x+y,lambda t,*a:intbits(a[:3])<5 and intbits(a[3:])<5 and B(t,intbits(a[:3]),intbits(a[3:])))
    return c,c.emit(o),valid,o

rng=random.Random(2215)
cases=0; rawchecks=0; gatechecks=0
for T,m,cores in [
    (0,0,[()]), (0,1,[()]),
    (5,1,[N.encode_formula((((0,1),),)),N.encode_formula((((0,0),),))]),
    (6,2,[N.encode_formula((((1,1),),)),N.encode_formula((((1,0),),))]),
    (8,1,[N.encode_formula((((0,1),(0,0)),)),N.encode_formula((((0,0),(0,0)),))]),
]:
    c,raw,v,out=parser(T,m)
    inputs=list(cores)
    if T:
        inputs += [tuple((1-b if k==1 else b) for k,b in enumerate(cores[0]))]
        inputs += [tuple(rng.randrange(2) for _ in range(3*T))]
    for F in inputs:
        for w in product((0,1),repeat=m):
            t=int(Q.val(bytes(Q.mark(F)),bytes(Q.mark(w))));cnt=0
            for x in range(8):
                a=c.assignment(tuple(F)+w+bits(3,x)+bits(3,0))
                assert a[v]==t
                ok=int(N.raw_verify(raw,a));assert ok==int(x<5 and B(t,x,0))
                cnt+=ok;rawchecks+=1
                # unique extension check: flipping predicate gate always violates
                if ok:
                    bad=a[:v]+(1-a[v],)+a[v+1:]
                    assert not N.raw_verify(raw,bad);gatechecks+=1
            assert cnt==2+2*t
            # unscaled count C itself, no subtract-and-renormalize matrix.
            assert ((cnt-2)%4!=0)==bool(t)
            cases+=1
    print('actual universal fixed-length parser',T,m,'gates',len(c.g),'raw bits',len(raw),flush=True)
print('actual universal Val count pairs',cases,'raw checks',rawchecks,'wrong auxiliary gate rejects',gatechecks,flush=True)

# One real full old Q on the universal verifier-plus-count-gadget formula.
# Its genuine separate assignment includes both symbolic raw F and w.
parsedC,raw,vg,og=parser(5,1)
P=Q.P
q=1
rs=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
E=N.serialize(rs,q,5); parsed=N.parse(E,5);q,rows=parsed
mach=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
hist=[P.snap(mach)];mach.step();hist.append(P.snap(mach));assert mach.s==q
F=N.encode_formula((((0,1),),))
W=parsedC.assignment(tuple(F)+(0,)+bits(3,1)+bits(3,0))
assert not Q.val(bytes(Q.mark(F)),bytes(Q.mark((0,)))) and N.raw_verify(raw,W)
record=P.build(E,raw,hist,1,W)
assert P.check_q(E,Q.mark(raw),Q.mark((1,)),bytearray(),record,parsed)
packet=Q.packet(record)
assert Q.qcheck(E,Q.mark((1,)),Q.mark(raw),bytearray(),packet,parsed)
print('actual universal-count raw full packed Q validation',len(raw),'packet bits',len(packet),'elapsed',mach.t,flush=True)

# Exact checker of row-specific cosets using small finite chain-ring modules.
def dot(a,b,M):return sum(x*y for x,y in zip(a,b))%M
def gens(V,p,s):
    M=p**s;r=len(V[0]);H={tuple(0 for _ in range(r))}
    for v in V:
        if v not in H:H={tuple((x+k*y)%M for x,y in zip(a,v)) for a in H for k in range(M)}
    T={tuple(p*x%M for x in a) for a in H};ix=[]
    for j,v in enumerate(V):
        if v in T:continue
        old=len(T);T={tuple((x+k*y)%M for x,y in zip(a,v)) for a in T for k in range(p)}
        assert len(T)==p*old
        ix.append(j)
    assert T==H and len(ix)<=r
    return ix

# Every column is augmented by 1; row coset is membership mod p^a.
# Different p, degree, shifts for different rows, all choices allowed to
# depend on row. Union of actual generators sees every outside-coset hit.
checks=0; unionchecks=0
for _ in range(80):
    rings=[(2,rng.randrange(1,4)),(3,rng.randrange(1,3))]
    data=[]
    for p,s in rings:
        M=p**s
        V=[tuple(rng.randrange(M) for _ in range(2))+(1,) for _ in range(8)]
        idx=gens(V,p,s);assert len(idx)<=3
        data.append((p,s,M,V,idx))
    U=set(j for _,_,_,_,idx in data for j in idx)
    for _ in range(12):
        allhit=set();seen=set()
        for p,s,M,V,idx in data:
            # Row-specific ideal threshold a; c arbitrary, unknown to advice.
            a=rng.randrange(s+1);shift=rng.randrange(M)
            u=tuple(rng.randrange(M) for _ in range(2))+((-shift)%M,)
            outside={j for j,v in enumerate(V) if dot(u,v,M)%(p**a)!=0}
            assert bool(outside)==any(j in outside for j in idx)
            allhit|=outside;seen|={j for j in U if j in outside};checks+=1
        assert bool(allhit)==bool(seen);unionchecks+=1
print('row-specific affine ideal controls',checks,'multi-prime union covers',unionchecks)
