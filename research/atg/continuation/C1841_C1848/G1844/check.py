from itertools import product,combinations
from pathlib import Path
from random import Random
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1844raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1844)
# A literal is (vertex, bit required); an atom is OR of 1 or 2 literals.
def evalC(C,mask):return all(any(mask[i] for i in cl) for cl in C)
def mask(A,d,upper):
    if upper:return tuple(any(d.get(i,s)==s for i,s in atom) for atom in A)
    return tuple(any(d.get(i)==s for i,s in atom) for atom in A)
def ext(m,J):return {i:int(i<=min(J)) for i in range(m) if i<=min(J) or i>max(J)}
def genB(m,A,C,J):
    E=ext(m,J);free=sorted(set(range(m))-set(E));out=[]
    for k in range(min(2,len(free))+1):
        for inds in combinations(free,k):
            for bits in product((0,1),repeat=k):
                rho=dict(zip(inds,bits))
                if not evalC(C,mask(A,E|rho,True)):
                    out.append(tuple((i,1-s) for i,s in rho.items()))
    return out
def evalcnf(B,d):return all(any(d[i]==s for i,s in cl) for cl in B)
def sat2(m,B):
    if () in B:return False
    adj=[[] for _ in range(2*m)]
    for cl in B:
        u,v=(cl[0],cl[-1]);a=2*u[0]+u[1];b=2*v[0]+v[1]
        adj[a^1].append(b);adj[b^1].append(a)
    def reach(a,b):
        q=[a];seen={a}
        while q:
            u=q.pop()
            if u==b:return True
            for v in adj[u]:
                if v not in seen:seen.add(v);q.append(v)
        return False
    return not any(reach(2*i,2*i+1) and reach(2*i+1,2*i) for i in range(m))
def route(m,A,C,J):
    e=ext(m,J);pos=evalC(C,mask(A,e,False));neg=not sat2(m,genB(m,A,C,J))
    assert not(pos and neg)
    return 'P' if pos else ('N' if neg else None)
def simplify(A,C,E):
    cls=[]
    for cc in C:
        cl=set(lit for a in cc for lit in A[a])
        if any(E.get(i)==s or (i,1-s) in cl for i,s in cl):continue
        cls.append(tuple((i,s) for i,s in cl if i not in E))
    return cls
def comps(I,Q):
    q=[min(I)-1]+sorted(Q)+[max(I)+1]
    return [tuple(range(a+1,b)) for a,b in zip(q,q[1:]) if a+1<b]
def greedy(I,routes):
    q=[];l=min(I);h=max(I)
    while l<=h:
        u=l;assert routes[l,l]
        while u<h and routes[l,u+1]:u+=1
        if u==h:break
        q.append(u+1);l=u+2
    return q
checks=exact=hered=opt=old=positives=negatives=0
for rep in range(680):
    m=rng.randint(2,8)
    # Every fourth case uses only old consecutive point leaves.
    if rep%4==0:A=[((i,0),(i+1,1)) for i in range(m-1)]
    else:
        A=[]
        for _ in range(rng.randint(2,12)):
            i,j=rng.randrange(m),rng.randrange(m)
            A.append(((i,rng.randrange(2)),) if rng.randrange(3)==0 else ((i,0),(j,1)))
    C=[tuple(rng.sample(range(len(A)),rng.randint(1,min(4,len(A))))) for _ in range(rng.randint(1,7))]
    routes={}
    for a in range(m-1):
        for b in range(a,m-1):
            J=tuple(range(a,b+1));E=ext(m,J);free=sorted(set(range(m))-set(E));B=genB(m,A,C,J)
            exactside=exactB=False
            for bits in product((0,1),repeat=len(free)):
                t=E|dict(zip(free,bits));sc=evalC(C,mask(A,t,True));sb=evalcnf(B,t)
                assert not sc or sb;checks+=1;exactside |= sc;exactB |= sb
            assert exactB==sat2(m,B)
            if max(map(len,simplify(A,C,E)),default=0)<=2:
                assert exactside==exactB;exact+=1
            R=route(m,A,C,J);routes[a,b]=R;positives+=R=='P';negatives+=R=='N'
            if rep%4==0:
                mandatory={i for i in range(m-1) if not evalC(C,[int(i!=k) for k in range(m-1)])}
                if set(J)<=mandatory:assert R=='N';old+=1
    for (a,b),R in routes.items():
        if R:
            for aa in range(a,b+1):
                for bb in range(aa,b+1):assert routes[aa,bb]==R;hered+=1
    I=tuple(range(m-1));Q=greedy(I,routes)
    optimum=min(len(Q0) for k in range(len(I)+1) for Q0 in combinations(I,k)
                if all(routes[min(J),max(J)] for J in comps(I,Q0)))
    assert len(Q)==optimum;opt+=1
# no mandatory path but disjunctive routes yield negative for full interval
A=[((0,0),(1,1)),((0,0),(2,1)),((1,0),(3,1)),((2,0),(3,1))];C=[(0,1),(2,),(3,)]
assert route(4,A,C,(0,1,2))=='N'
assert greedy((0,1,2),{(a,b):route(4,A,C,tuple(range(a,b+1))) for a in range(3) for b in range(a,3)})==[]
A2=[((0,0),(1,1)),((2,1),),((1,0),),((2,0),)];C2=C
assert route(4,A2,C2,(0,1,2))=='N'
print(f'{checks} actual side-completion clause soundness controls; {exact} exact width-two cases; {hered} hereditary controls; {opt} exact pivot optima; {old} previous mandatory interval checks; {positives} positive/{negatives} negative interval routes; 2 disjunctive strict examples')
# Pinned raw compiler, one payload bit per leaf in toy public-side relation.
# side atom payload must be 0; jump payload selects the first or second literal.
def leaf(atom,xs):
    allowed=[int(xs[i]==s) for i,s in atom]
    out=[]
    if len(atom)==1:
        out.append(((0,0),))
        if not allowed[0]:out.append(((0,1),))
    else:
        if not allowed[0]:out.append(((0,1),))
        if not allowed[1]:out.append(((0,0),))
    out.append(((0,0),(0,1)))
    return P.encode(tuple(out))
def builder(A,C,xs):
    n=len(A);H=[leaf(atom,xs) for atom in A];F=[]
    for i,h in enumerate(H):
        for cl in P.parse(h):F.append(((i,0),)+tuple((n+i+v,s) for v,s in cl))
    F.extend(tuple((i,1) for i in cl) for cl in C)
    return P.encode(tuple(F)),H
rawcases=rawbits=good=bad=projection=0
for rep in range(220):
    m=rng.randint(2,5);j=rng.randrange(m-1);xs=tuple(int(i<=j) for i in range(m));a=rng.randrange(j+1);b=rng.randrange(j,m-1);J=tuple(range(a,b+1))
    n=rng.randint(2,7);A=[]
    for _ in range(n):
        i,k=rng.randrange(m),rng.randrange(m)
        A.append(((i,rng.randrange(2)),) if rng.randrange(3)==0 else ((i,0),(k,1)))
    C=[tuple(rng.sample(range(n),rng.randint(1,min(3,n)))) for _ in range(rng.randint(1,4))]
    if rep%11==0:m=4;xs=(1,1,0,0);J=(0,1,2);A=[((0,0),(1,1)),((0,0),(2,1)),((1,0),(3,1)),((2,0),(3,1))];C=[(0,1),(2,),(3,)];n=len(A)
    F,H=builder(A,C,xs);R=route(m,A,C,J)
    if not R:continue
    if R=='P':
        E=ext(m,J);selected=mask(A,E,False);payload=[]
        for i,atom in enumerate(A):
            val=next((k for k,(v,s) in enumerate(atom) if E.get(v)==s),0)
            payload.append(val if selected[i] else 0)
        w=tuple(map(int,selected))+tuple(payload);assert P.verify(F,P.mark(w));good+=1
        for i,v in enumerate(selected):
            if v:assert P.verify(H[i],P.mark((payload[i],)));projection+=1
    else:
        for w in product((0,1),repeat=2*n):assert not P.verify(F,P.mark(w));bad+=1
    rawcases+=1;rawbits+=len(F)
print(f'{rawcases} pinned raw fixtures; {good} actual positive lifted assignments and {projection} marked selected-leaf projections; {bad} exhaustive rejected negative assignments; {rawbits} raw bits')
