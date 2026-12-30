from itertools import product,combinations
from random import Random
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1860raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1860)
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

# An explicit menu of two genuinely equivalent monotone OR recipes with same leaves.
def menu(m):
    A=[]
    for _ in range(rng.randint(1,3)):
        i,j=rng.randrange(m),rng.randrange(m)
        A.append(((i,rng.randrange(2)),) if rng.randrange(2) else ((i,0),(j,1)))
    return A,[Circuit(A,[tuple(range(len(A)))],False),Circuit(A,[(i,) for i in range(len(A))],True)]
def randomB(l):
    G=[];N=l
    for _ in range(rng.randint(2,7)):
        op=rng.choice(('and','or','not','xor'));a=rng.randrange(N);b=rng.randrange(N);G.append((op,a,b));N+=1
    return G

def rails(G,P,N):
    r=list(zip(map(bool,P),map(bool,N)))
    for op,a,b in G:
        x,y=r[a];u,v=r[b]
        if op=='and':z=(x and u,y or v)
        elif op=='or':z=(x or u,y and v)
        elif op=='not':z=(y,x)
        else:z=((x and v) or (y and u),(x and u) or (y and v))
        r.append(z)
    return r[-1]

def comps0(a,b,Q):
    q=[a-1]+sorted(Q)+[b+1]
    return [(u+1,v-1) for u,v in zip(q,q[1:]) if u+1<v]
checks=optima=allroute=improved=menumasks=sidechecks=0
for rep in range(300):
    m=rng.randint(2,8);l=rng.randint(2,6);G=randomB(l);menus=[menu(m) for i in range(l)]
    MR=[[routes(m,C) for C in Cs] for A,Cs in menus]
    R={};single=[]
    for i,(A,Cs) in enumerate(menus):
        val=[Cs[0].val(m,j) for j in range(m-1)];assert val==[Cs[1].val(m,j) for j in range(m-1)];single.append(val)
        for mask in product((0,1),repeat=len(A)):
            assert Cs[0].eval(mask)==Cs[1].eval(mask);menumasks+=1
    for J in intervals(m):
        a,b=J;v=[(any(T[J]=='P' for T in M),any(T[J]=='N' for T in M)) for M in MR];p0,n0=map(list,zip(*v));assert all(not(p and n) for p,n in v)
        P0,N0=rails(G,p0,n0);assert not(P0 and N0);R[J]='P' if P0 else ('N' if N0 else None)
        for j in range(a,b+1):
            t=[val[j] for val in single];true,false=rails(G,t,[not q for q in t]);assert true!=false
            assert not P0 or true;assert not N0 or false;checks+=1
        # Positive and negative composite side-leaf receipt lower mask agree with direct rails.
        # D_i lower derives exactly negative route on one of all explicit menu receipts.
        kp=[];kn=[];E=ext(m,J)
        for i,(A,Cs) in enumerate(menus):
            kp.append(any(C.eval(C.mask(E,False)) for C in Cs))
            DR=[readout(m,C,MR[i][k])[0] for k,C in enumerate(Cs)]
            kn.append(any(D.eval(D.mask(E,False)) for D in DR))
        assert rails(G,kp,kn)==(P0,N0);sidechecks+=1
        if all(p or n for p,n in v):assert R[J];allroute+=1
    for a,b in intervals(m):
        Q=greedy(a,b,R);best=min(len(Q0) for k in range(b-a+2) for Q0 in combinations(range(a,b+1),k) if all(R[K] for K in comps0(a,b,Q0)))
        assert len(Q)==best;optima+=1
        # Menu base route tables, and common known-sign partition.
        base=[{J:next((T[J] for T in M if T[J]),None) for J in intervals(m)} for M in MR]
        common={J:all(T[J] for T in base) for J in intervals(m)};CQ=greedy(a,b,common)
        union=set().union(*(set(greedy(a,b,T)) for T in base));assert len(Q)<=len(CQ)<=len(union);improved+=len(Q)<len(CQ)
print(f'{checks} actual boundary-completion dual-rail checks; {menumasks} equivalent menu masks; {sidechecks} composite side lower masks; {allroute} all-sign route checks; {optima} exact lazy/common greedy optima; {improved} strict lazy pivot reductions',flush=True)
# Actual raw toy base positive, and menu negative record with explicit receipt/interval selector.
def leaf(atom,xs):
    allowed=[int(xs[i]==s) for i,s in atom];cl=[]
    if len(atom)==1:
        cl.append(((0,0),))
        if not allowed[0]:cl.append(((0,1),))
    else:
        if not allowed[0]:cl.append(((0,1),))
        if not allowed[1]:cl.append(((0,0),))
    cl.append(((0,0),(0,1)))
    return P.encode(tuple(cl))
def make_base(m,A,Cs,xs):
    n=len(A);H=[leaf(atom,xs) for atom in A];cl=[]
    for i,h in enumerate(H):
        for c in P.parse(h):cl.append(((i,0),)+tuple((n+i+v,s) for v,s in c))
    cl.append(tuple((i,1) for i in range(n)));pos=P.encode(tuple(cl));pw=None
    for i,atom in enumerate(A):
        for j,(v,s) in enumerate(atom):
            if xs[v]==s:
                w=[int(k==i) for k in range(n)]+[j if k==i else 0 for k in range(n)]
                assert P.verify(pos,P.mark(w));pw=tuple(w);break
        if pw is not None:break
    R=[routes(m,C) for C in Cs];I=[(r,J) for r in range(len(Cs)) for J in intervals(m)];N=len(I);
    flags=[int(R[r][J]=='N') for r,J in I];cl=[tuple((i,1) for i in range(N))]
    cl.extend(((i,0),(j,0)) for i in range(N) for j in range(i+1,N))
    for i,(r,J) in enumerate(I):
        cl.append(((N+i,flags[i]),));cl.append(((i,0),(N+i,1)))
        for v,s in ext(m,J).items():
            cl.append(((i,0),(2*N+v,s)))
            if xs[v]!=s:cl.append(((i,0),))
    for i in range(2*N+m):cl.append(((i,0),(i,1)))
    neg=P.encode(tuple(cl));nw=None;negchoices=0
    for i,(r,J) in enumerate(I):
        w=[int(k==i) for k in range(N)]+flags+[ext(m,J).get(v,0) for v in range(m)]
        ok=P.verify(neg,P.mark(w));assert ok==(flags[i]==1 and all(xs[v]==s for v,s in ext(m,J).items()))
        if ok:
            nw=tuple(w);negchoices+=1
    assert not(pw and nw)
    return (pos,2*n,pw),(neg,2*N+m,nw),negchoices
# actual dual rail Tseitin gate graph, separate selected base positive/negative raw blocks
# width n payload supplied for each selected sign, unused fields guarded.
def make_top(base,G,positive,total=False):
    l=len(base);cl=[];offset=2*l;payload=[];widths=[]
    for i,pair in enumerate(base):
        cl.append(((i,0),(l+i,0)))
        if total:cl.append(((i,1),(l+i,1)))
        for sg,(F,n,w) in enumerate(pair):
            sel=i+sg*l
            for c in P.parse(F):cl.append(((sel,0),)+tuple((offset+v,s) for v,s in c))
            for v in range(n):cl.append(((offset+v,0),(offset+v,1)))
            payload.append((sel,n,w));offset+=n
    nodes=[];rail=[(i,i+l) for i in range(l)]
    def gate(op,a,b):
        z=offset+len(nodes);nodes.append((op,a,b));
        if op=='and':cl.extend([((z,0),(a,1)),((z,0),(b,1)),((z,1),(a,0),(b,0))])
        else:cl.extend([((z,1),(a,0)),((z,1),(b,0)),((z,0),(a,1),(b,1))])
        return z
    for op,a,b in G:
        x,y=rail[a];u,v=rail[b]
        if op=='and':q=(gate('and',x,u),gate('or',y,v))
        elif op=='or':q=(gate('or',x,u),gate('and',y,v))
        elif op=='not':q=(y,x)
        else:q=(gate('or',gate('and',x,v),gate('and',y,u)),gate('or',gate('and',x,u),gate('and',y,v)))
        rail.append(q)
    cl.append(((rail[-1][0 if positive else 1],1),));F=P.encode(tuple(cl))
    def witness(mask):
        z=[int(s==1) for s in mask]+[int(s==-1) for s in mask];assert len(z)==2*l
        for sel,n,w in payload:z.extend(w if z[sel] and w else [0]*n)
        assert len(z)==offset
        for op,a,b in nodes:z.append((z[a]&z[b]) if op=='and' else (z[a]|z[b]))
        return tuple(z)
    return F,witness

fixtures=rawbits=actualchecked=realplus=realminus=totalplus=invalidselected=strict=menuchoices=0
for t in range(48):
    m=rng.randint(2,4);l=rng.randint(2,4);j=rng.randrange(m-1);xs=tuple(int(i<=j) for i in range(m)) if t%2 else tuple(rng.randrange(2) for i in range(m));G=randomB(l);M=[menu(m) for _ in range(l)];base=[]
    for A,Cs in M:
        p,n,k=make_base(m,A,Cs,xs);base.append((p,n));menuchoices+=k
    F,Fw=make_top(base,G,True);N,Nw=make_top(base,G,False);T,Tw=make_top(base,G,True,True)
    rawbits+=len(F)+len(N)+len(T);fixtures+=1
    for mask0 in product((-1,0,1),repeat=l):
        valid=all(s==0 or base[i][0 if s==1 else 1][2] is not None for i,s in enumerate(mask0));pr,ne=rails(G,[s==1 for s in mask0],[s==-1 for s in mask0]);assert not(pr and ne)
        fp=P.verify(F,P.mark(Fw(mask0)));fn=P.verify(N,P.mark(Nw(mask0)));tp=P.verify(T,P.mark(Tw(mask0)));actualchecked+=3
        assert fp==(valid and pr);assert fn==(valid and ne);assert tp==(valid and pr and all(mask0));realplus+=fp;realminus+=fn;totalplus+=tp;invalidselected+=not valid;strict+=fp and not tp
print(f'{fixtures} actual pinned dual-rail signed-status raw fixtures; {rawbits} raw bits; {actualchecked} positive,negative,total raw assignment checks; {realplus} genuine lazy positives, {realminus} genuine top negative records, {totalplus} total positives, {invalidselected} unavailable-sign trials, {strict} lazy-only positive witnesses; {menuchoices} actual menu negative choice validations',flush=True)
