from pathlib import Path
from itertools import product
from collections import Counter
import random,sys
C=Path(__file__).resolve().parents[2]
base=C/'C2265_C2272/R2265/check.py';env={'__file__':str(base)}
exec(base.read_text().split('rng=random.Random(2265)')[0],env)
zero,add,span,dim,contract,nodes,leaves=(env[k] for k in ('zero','add','span','dim','contract','nodes','leaves'))
def dot(a,b,p):return sum(x*y for x,y in zip(a,b))%p
def lincomb(V,x,p,m):return tuple(sum(a*v[j] for a,v in zip(x,V))%p for j in range(m))
def basis(S,p,m):
    G=[];T={zero(m)}
    for v in sorted(S):
        if v not in T:G.append(v);T=span(G,p,m)
    assert T==S
    return G
rng=random.Random(2273);tests=0;cells=0;cuts=0;hidden=0
for p in (2,3):
    for rep in range(64):
        m=3
        V={u:[tuple(rng.randrange(p) for _ in range(m)) for __ in range(rng.randrange(0,3))] for u in leaves}
        L=sum((V[u] for u in leaves),[]);n=len(L)
        if n>6:continue
        rankL=dim(span(L,p,m),p);hidden+=m-rankL
        K={x for x in product(range(p),repeat=n) if lincomb(L,x,p,m)==zero(m)}
        A=basis(K,p,n);assert len(A)==n-rankL
        cols=list(zip(*A)) if A else [() for _ in range(n)]
        # No nontrivial kernel rows means zero-dimensional ambient columns.
        sp={};off=0
        for u in leaves:
            sp[u]=cols[off:off+len(V[u])];off+=len(V[u])
        d=len(A)
        for v in nodes[1:]:
            I=[u for u in leaves if u.startswith(v)]
            J=[u for u in leaves if u not in I]
            U=span(sum((sp[u] for u in I),[]),p,d);W=span(sum((sp[u] for u in J),[]),p,d)
            EI=span(sum((V[u] for u in I),[]),p,m);EJ=span(sum((V[u] for u in J),[]),p,m)
            assert dim(U&W,p)==dim(EI&EJ,p);cuts+=1
        views={tuple(dot(a,z,p) for a in L) for z in product(range(p),repeat=m)}
        for y in product(range(p),repeat=n):
            assert (all(dot(a,y,p)==0 for a in A))==(y in views);cells+=1
        weights={};D={}
        for u in leaves:
            weights[u]={y:rng.randrange(3) for y in product(range(p),repeat=len(V[u]))}
            H=Counter()
            for y,c in weights[u].items():
                H[lincomb(sp[u],y,p,d)]+=c
            D[u,()]=H
        count=0
        for z in product(range(p),repeat=m):
            prodw=1
            for u in leaves:prodw*=weights[u][tuple(dot(a,z,p) for a in V[u])]
            count+=prodw
        bb={u:() for u in nodes}
        mod=3**12
        z,bound=contract(bb,sp,D,p,d,mod)
        assert z*p**(m-rankL)==count;tests+=1
print('linear mode quotient random weighted networks',tests,'view cells',cells,'cut dimensions',cuts,'hidden dims total',hidden)
# Actual raw dense invertible recoding z -> x = z xor parity(z), m even.
# Side-private nonlinear row legality, column projection to actual x bits.
old=C/'C2233_C2240/G2236/check.py';e={'__file__':str(old)}
exec(old.read_text().split('rng=random.Random(2236)')[0],e)
Circuit,bits=e['Circuit'],e['bits']
sys.path.insert(0,str(C/'C2241_C2248/D2242'))
from trellis import Q
N=Q.N;P=Q.P
def qpacket(F,u):
    E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
    ep=N.parse(E,5);M=N.Machine(F,5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,F,hist,1,u)))
    assert Q.qcheck(E,Q.mark((1,)),Q.mark(F),b'',z,ep)
    return z
rows=0;checks=0;counts=0;qpack=0;swaps=0;bitsfull=0
for m,j in ((6,1),(8,2),(10,2)):
    circuit=Circuit(m);t=0
    for i in range(1,m):t=circuit.gate((t,i),lambda a,b:a^b)
    X=[circuit.gate((t,i),lambda a,b:a^b) for i in range(m)]
    # Shared observed first j, row-private next two (nonlinear OR),
    # columns observe first j plus last two. Remaining truly hidden.
    IR=list(range(j+2));IC=list(range(j))+[m-2,m-1]
    L=[tuple(int(a!=b) for b in range(m)) for a in range(m)]
    assert dim(span([L[i] for i in IR],2,m)&span([L[i] for i in IC],2,m),2)==j
    # Every raw mode bit appears in both sides' observation families.
    assert all(any(L[i][k] for i in IR) and any(L[i][k] for i in IC) for k in range(m))
    for r in range(1<<j):
        cs=[((X[i],(r>>i)&1),) for i in range(j)]+[((X[j],1),(X[j+1],1))]
        circuit.C.extend(cs);F=circuit.raw();rows+=1
        # Count actual valid full records by bijective x parametrization.
        Ws=[]
        for x in product((0,1),repeat=m):
            parity=sum(x)%2;z=tuple(a^parity for a in x)
            a=circuit.assignment(z)
            assert tuple(a[i] for i in X)==x
            expect=all(x[i]==(r>>i)&1 for i in range(j)) and bool(x[j] or x[j+1])
            assert N.raw_verify(F,a)==expect
            if expect:Ws.append(a)
            counts+=1
        for col in product((0,1),repeat=len(IC)):
            support=all(col[i]==(r>>i)&1 for i in range(j))
            good=[a for a in Ws if tuple(a[X[i]] for i in IC)==col]
            assert len(good)==(3*2**(m-j-4) if support else 0)
            # Paid direct row/column repair, no need to enumerate private z.
            if support:
                x=[0]*m
                for i,v in zip(IC,col):x[i]=v
                x[j]=1;x[j+1]=0
                parity=sum(x)%2;a=circuit.assignment(tuple(v^parity for v in x))
                assert N.raw_verify(F,a) and tuple(a[X[i]] for i in IC)==col
                if r==0 and not any(col):
                    z=qpacket(F,good[-1]);z2=qpacket(F,a)
                    assert Q.fields(z)[:-1]==Q.fields(z2)[:-1]
                    swaps+=int(z!=z2);qpack+=2;bitsfull+=len(z)+len(z2)
            checks+=1
        del circuit.C[-len(cs):]
    print('dense actual recoding modes',m,'cut overlap',j,'gates',len(circuit.g),'raw bits',len(F))
print('dense actual raw rows',rows,'full assignment Val checks',counts,'projected count/repair cells',checks,'full Q',qpack,'changed',swaps,'bits',bitsfull)
