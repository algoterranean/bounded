from itertools import product,combinations
from random import Random
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1852raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1852)
# 0-based vertices; boundary i = last U vertex, leaves are disjunctions of signed vertex literals.
class Circuit:
    def __init__(self,A,terms,dnf=False):self.A=A;self.terms=terms;self.dnf=dnf
    def eval(self,mask):
        if self.dnf:return any(all(mask[k] for k in T) for T in self.terms)
        return all(any(mask[k] for k in T) for T in self.terms)
    def mask(self,d,upper):
        if upper:return tuple(any(d.get(i,s)==s for i,s in L) for L in self.A)
        return tuple(any(d.get(i)==s for i,s in L) for L in self.A)
    def val(self,m,j):return self.eval(self.mask({i:int(i<=j) for i in range(m)},True))
def ext(m,J):
    a,b=J
    return {i:int(i<=a) for i in range(m) if i<=a or i>b}
def intervals(m):return [(a,b) for a in range(m-1) for b in range(a,m-1)]
def conflict(m,C,J):
    E=ext(m,J);free=tuple(i for i in range(m) if i not in E);B=[]
    for k in range(min(2,len(free))+1):
        for inds in combinations(free,k):
            for bits in product((0,1),repeat=k):
                r=dict(zip(inds,bits));d=E|r
                if not C.eval(C.mask(d,True)):B.append(tuple((i,1-s) for i,s in r.items()))
    return B
def sat2(m,B):
    if () in B:return False
    adj=[set() for _ in range(2*m)]
    for cl in B:
        x,y=cl[0],cl[-1];a=2*x[0]+x[1];b=2*y[0]+y[1]
        adj[a^1].add(b);adj[b^1].add(a)
    def reach(x,y):
        stack=[x];seen={x}
        while stack:
            i=stack.pop()
            if i==y:return True
            for j in adj[i]-seen:stack.append(j);seen.add(j)
        return False
    return not any(reach(2*i,2*i+1) and reach(2*i+1,2*i) for i in range(m))
def routes(m,C):
    ans={}
    for J in intervals(m):
        E=ext(m,J);pos=C.eval(C.mask(E,False));neg=not sat2(m,conflict(m,C,J));assert not(pos and neg)
        ans[J]='P' if pos else ('N' if neg else None)
    return ans
def readout(m,C,R):
    A=[((i,1),) for i in range(m)]+[((i,0),) for i in range(m)]
    I=[J for J in intervals(m) if R[J]=='N'];T=[]
    for J in I:T.append(tuple(i if s else m+i for i,s in ext(m,J).items()))
    return Circuit(A,T,True),I

def comps(a,b,Q):
    q=[a-1]+sorted(Q)+[b+1]
    return [(u+1,v-1) for u,v in zip(q,q[1:]) if u+1<v]
def greedy(a,b,R):
    Q=[]
    while a<=b:
        k=a;assert R[a,k]
        while k<b and R[a,k+1]:k+=1
        if k==b:break
        Q.append(k+1);a=k+2
    return Q
def transition_cover(vals,a,b):
    ans=0;run=0
    for i in range(a,b):
        if vals[i]!=vals[i+1]:run+=1
        else:ans+=(run+1)//2;run=0
    return ans+(run+1)//2

def randomC(m):
    A=[]
    for _ in range(rng.randint(2,14)):
        i,j=rng.randrange(m),rng.randrange(m)
        A.append(((i,rng.randrange(2)),) if rng.randrange(3)==0 else ((i,0),(j,1)))
    terms=[tuple(rng.sample(range(len(A)),rng.randint(1,min(5,len(A))))) for _ in range(rng.randint(1,7))]
    return Circuit(A,terms,rng.randrange(2)==0)

checks=greedychecks=coverchecks=strict=alltrue=allfalse=0
for rep in range(420):
    m=rng.randint(2,9);C=randomC(m);R=routes(m,C);D,I=readout(m,C,R);S=routes(m,D);D2,I2=readout(m,D,S);T=routes(m,D2)
    vals=[C.val(m,j) for j in range(m-1)]
    assert [D.val(m,j) for j in range(m-1)]==[not x for x in vals]
    assert [D2.val(m,j) for j in range(m-1)]==vals
    for a,b in intervals(m):
        J=(a,b);v=vals[a:b+1]
        assert (S[J]=='P')==(R[J]=='N')
        assert (S[J]=='N')==all(v)
        assert (T[J]=='P')==all(v)
        assert (T[J]=='N')==(not any(v))
        assert all(not R[K] or S[K] for K in [J])
        if all(v):alltrue+=1
        if not any(v):allfalse+=1
        c0=len(greedy(a,b,R));c1=len(greedy(a,b,S));c2=len(greedy(a,b,T))
        assert c2<=c1<=c0
        assert c2==transition_cover(vals,a,b)
        strict+=c2<c0;checks+=1;greedychecks+=1
        if b-a<=5:
            best=min(len(Q) for k in range(b-a+2) for Q in combinations(range(a,b+1),k) if all(T[K] for K in comps(a,b,Q)))
            assert c2==best;coverchecks+=1
# Explicit U_i OR V_i, all singleton true but no common witness on a containing interval.
m=4;C=Circuit([((1,1),),((1,0),)],[(0,1)],False);R=routes(m,C);D,I=readout(m,C,R);S=routes(m,D);D2,I2=readout(m,D,S);T=routes(m,D2)
assert R[0,2] is None and S[0,2]=='N' and T[0,2]=='P'
print(f'{checks} paired exact readout interval identities; {greedychecks} monotone greedy-cost comparisons; {coverchecks} exact transition-cover exhaustives; {strict} double-readout strict reductions; {alltrue} all-positive/{allfalse} all-negative intervals; explicit U-or-V fixture passes',flush=True)
# Actual toy raw readout is one-hot choice of every interval, forced structural N flag,
# and actual exterior side-witness payload bits. Every selected guard must validate.
def raw_readout(m,R,xs):
    I=intervals(m);N=len(I);cls=[tuple((i,1) for i in range(N))]
    cls.extend(((i,0),(j,0)) for i in range(N) for j in range(i+1,N))
    # A real structural flag is forced from the explicit fixed receipt's evaluated N(J).
    # Clauses encode selector implying that flag, then actual side-verifier checks.
    for i,J in enumerate(I):
        flag=N+i
        cls.append(((flag,int(R[J]=='N')),));cls.append(((i,0),(flag,1)))
        for v,s in ext(m,J).items():
            cls.append(((i,0),(2*N+v,s)))
            if xs[v]!=s:cls.append(((i,0),))
    for i in range(2*N+m):cls.append(((i,0),(i,1)))
    return P.encode(tuple(cls)),I

def project(F,I,R,raw,m,xs,w):
    assert P.verify(F,P.mark(w));N=len(I)
    i=next(i for i in range(N) if w[i]);assert sum(w[:N])==1
    J=I[i];assert R[J]=='N' and w[N+i]==1
    E=ext(m,J);side=tuple(range(2*m));selected=set();payload={}
    for v,s in E.items():
        assert w[2*N+v]==s==xs[v];k=v if s else m+v;selected.add(k);payload[k]=w[2*N+v]
    return selected,payload

def lift(F,I,R,D,termsI,m,xs,mask,payload):
    i=next(i for i,T in enumerate(D.terms) if set(T)<=mask);J=termsI[i];n=len(I);ii=I.index(J)
    assert R[J]=='N';w=[int(k==ii) for k in range(n)]+[int(R[J0]=='N') for J0 in I]+[0]*m
    for v,s in ext(m,J).items():
        k=v if s else m+v;assert payload[k]==xs[v]==s;w[2*n+v]=payload[k]
    w=tuple(w);assert P.verify(F,P.mark(w));return w

fixtures=actualbits=rawtests=proj=lifted=badstruct=0
for rep in range(190):
    m=rng.randint(2,5);C=randomC(m);R=routes(m,C);D,DI=readout(m,C,R);S=routes(m,D);D2,D2I=readout(m,D,S)
    if rep%3==0:
        j=rng.randrange(m-1);xs=tuple(int(i<=j) for i in range(m))
    else:xs=tuple(rng.randrange(2) for _ in range(m))
    for UU,DD,II in ((R,D,DI),(S,D2,D2I)):
        F,I=raw_readout(m,UU,xs);N=len(I);actualbits+=len(F);fixtures+=1
        truthmask=set(i if xs[i] else m+i for i in range(m));payload={i if xs[i] else m+i:xs[i] for i in range(m)}
        expected=DD.eval([i in truthmask for i in range(2*m)])
        # All selectors/flags legal are unique given chosen interval, exhaust every payload.
        seen=False
        flags=[int(UU[J]=='N') for J in I]
        # Actual malformed selector/metadata cannot create accepted records.
        assert not P.verify(F,P.mark(tuple([0]*N+flags+[0]*m)));badstruct+=1
        if N>1:
            assert not P.verify(F,P.mark(tuple([1,1]+[0]*(N-2)+flags+[0]*m)));badstruct+=1
        for i in range(N):
            badflags=flags[:];badflags[i]^=1
            assert not P.verify(F,P.mark(tuple([int(k==i) for k in range(N)]+badflags+[0]*m)));badstruct+=1
        for i,J in enumerate(I):
            sel=[int(k==i) for k in range(N)]
            for ww in product((0,1),repeat=m):
                w=tuple(sel+flags+list(ww));ok=P.verify(F,P.mark(w));rawtests+=1
                assert ok==(UU[J]=='N' and all(ww[v]==s==xs[v] for v,s in ext(m,J).items()))
                if ok:
                    seen=True;M,Q=project(F,I,UU,None,m,xs,w);assert DD.eval([i in M for i in range(2*m)]);assert M<=truthmask;proj+=1
        assert seen==expected
        if expected:
            w=lift(F,I,UU,DD,II,m,xs,truthmask,payload);M,Q=project(F,I,UU,None,m,xs,w);assert DD.eval([i in M for i in range(2*m)]);lifted+=1
print(f'{fixtures} genuine pinned raw interval-readout fixtures; {actualbits} raw bits; {rawtests} actual one-hot/structural-flag payload assignments; {proj} genuine positive projections; {lifted} marked positive lifts; {badstruct} malformed selector/metadata rejections',flush=True)
