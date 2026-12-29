from pathlib import Path
from itertools import product
import random,sys
C=Path(__file__).resolve().parents[2]
base=C/'C2249_C2256/R2249/check.py'; env={'__file__':str(base)}
exec(base.read_text().split('rng=random.Random(2249)')[0],env)
zero,add,neg,span,dim,tree_leaves = (env[k] for k in ('zero','add','neg','span','dim','tree_leaves'))
def affine_net(t,spaces,lists,offset,p,m,mod):
    allidx=set(tree_leaves(t));bonds=[]
    def go(t):
        ids=set(tree_leaves(t))
        U=span([v for i in ids for v in spaces[i]],p,m)
        V=span([v for i in allidx-ids for v in spaces[i]],p,m)
        H=U&V;bonds.append(len(H))
        if isinstance(t,int):
            S=span(lists[t],p,m);A={add(x,offset[t],p) for x in S}
            assert A<=U
            f=pow(p,len(lists[t])-dim(S,p),mod)
            return {y:f for y in H&A}
        L,R=go(t[0]),go(t[1]);out={}
        for a,b in product(L,R):
            c=add(a,b,p)
            if c in H:out[c]=(out.get(c,0)+L[a]*R[b])%mod
        return out
    return go(t).get(zero(m),0),max(bonds)
rng=random.Random(2257);tests=0;yes=0;no=0;cancel=0
for p,q in ((2,3),(3,2),(5,2)):
    for tree in (((0,1),(2,3)),(0,(1,(2,3)))):
        for rep in range(60):
            m=3
            sp=[[tuple(rng.randrange(p) for _ in range(m)) for d in range(rng.randrange(0,3))] for i in range(4)]
            ls=[[rng.choice(sorted(span(U,p,m))) for _ in range(rng.randrange(0,3))] for U in sp]
            off=[rng.choice(sorted(span(U,p,m))) for U in sp]
            T=span(sum(ls,[]),p,m);b=zero(m)
            for x in off:b=add(b,x,p)
            h=sum(map(len,ls))-dim(T,p)
            K=p**h if neg(b,p) in T else 0
            yes+=bool(K);no+=not K;cancel+=bool(K and K%p==0)
            for mod in (p,p*p,q,q*q,q**4):
                result,_=affine_net(tree,sp,ls,off,p,m,mod)
                assert result==K%mod
                if mod%p:assert (result!=0)==bool(K)
                tests+=1
print('affine opposite-prime tree contractions',tests,'feasible',yes,'infeasible',no,'defining-prime cancellations',cancel)
# Genuine varying raw XOR rows, column = selected exposed pair syndromes.
# D2242 repair runs on actual original raw, not algebra-only surrogate.
sys.path.insert(0,str(C/'C2241_C2248/D2242'))
from trellis import Q,repair,dotcols
N=Q.N;P=Q.P
def raw(cs):return bytes(Q.mark(N.encode_formula(tuple(cs))))
def eqpair(i,b):
    # x xor y = b: if b=0, (¬x∨y)&(x∨¬y); if b=1, reverse y.
    x=2*i;y=x+1
    return [((x,0),(y,1-b)),((x,1),(y,b))]
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=Q.mark((1,))
def packet(F,u):
    M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,u)))
    assert Q.qcheck(E,clock,F,b'',z,ep)
    return z
rows=0;rawchecks=0;packets=0;changed=0;bitsfull=0
for j,b in ((1,3),(2,4),(3,5)):
    L=tuple(1<<(i//2) if i//2<j else 0 for i in range(2*b))
    for row in range(1<<j):
        # Remaining private offsets vary with row and are not exposed.
        rr=[(row>>i)&1 if i<j else ((row+i)&1) for i in range(b)]
        F=raw(sum((eqpair(i,x) for i,x in enumerate(rr)),[]))
        for col in range(1<<j):
            count=0;witness=None
            for x in product((0,1),repeat=b):
                u=tuple(v for i in range(b) for v in (x[i],x[i]^rr[i]))
                assert Q.val(F,Q.mark(u))
                if dotcols(L,u)==col:count+=1;witness=u
            assert count==(2**b if row==col else 0)
            st,w,metrics=repair(F,L,col,j,8)
            assert (st=='yes')==(row==col)
            if row==col:
                assert Q.val(F,w) and dotcols(L,Q.unmark(w))==col
                if row==0:
                    z=packet(F,witness);z2=packet(F,Q.unmark(w))
                    assert Q.fields(z)[:-1]==Q.fields(z2)[:-1]
                    packets+=2;changed+=int(z!=z2);bitsfull+=len(z)+len(z2)
            assert (count%3!=0)==(row==col) and count%2==0
            rawchecks+=1
        rows+=1
print('actual affine raw rows',rows,'crossed projected syndromes',rawchecks,'full Q',packets,'changed',changed,'bits',bitsfull)
# Opposite-prime support is not closed under adding arbitrary feasible
# branches: three disjoint singleton affine branches of one genuine CNF.
F=raw([((0,0),(1,0))])
W=[u for u in product((0,1),repeat=2) if Q.val(F,Q.mark(u))]
assert len(W)==3 and sum(1 for _ in W)%3==0
z=packet(F,W[0]);assert z
print('actual 3 disjoint singleton affine branches cancel mod3',len(W),'full Q',1)
