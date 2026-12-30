"""Direct chain-ring mixed-order Boolean identity and witness search.
No field reduction; actual raw historical Val controls."""
from itertools import product
from dataclasses import dataclass
from pathlib import Path
import random,sys
P=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(P/"C2009_C2016/G2012"))
import outer as Q

def dot(a,b,M):return sum(x*y for x,y in zip(a,b))%M
def mv(A,v,M):return tuple(dot(row,v,M) for row in A)
def apply(cols,d,r,M):return tuple(sum(c[i]*a for c,a in zip(cols,d))%M for i in range(r))
def valp(x,p,s):
    if x==0:return s
    k=0
    while x%p==0:x//=p;k+=1
    return k

def solve(cols,t,p,s):
    M=p**s;t=list(t);cols=[list(c) for c in cols]
    if not any(t):return [0]*len(cols)
    if not any(any(c) for c in cols):return None
    a,i,j=min((valp(x,p,s),i,j) for j,c in enumerate(cols) for i,x in enumerate(c) if x)
    D=p**a
    if t[i]%D:return None
    u=pow(cols[j][i]//D,-1,M);v=[u*x%M for x in cols[j]]
    others=cols[:j]+cols[j+1:];q=[c[i]//D for c in others];z=t[i]//D
    def elim(c,k):
        r=[(x-k*y)%M for x,y in zip(c,v)]
        assert r[i]==0
        return r[:i]+r[i+1:]
    d=solve([elim(c,k) for c,k in zip(others,q)],elim(t,z),p,s)
    if d is None:return None
    d.insert(j,u*(z-sum(x*y for x,y in zip(q,d)))%M)
    assert apply(cols,d,len(t),M)==tuple(t)
    return d

def prune(items,p,s):
    items=list(items);i=0
    while i<len(items):
        oth=items[:i]+items[i+1:]
        if solve([v for _,v in oth],items[i][1],p,s) is not None:items=oth
        else:i+=1
    return items

@dataclass
class Prog:
    order:tuple
    mats:dict
    init:tuple
    row:tuple
    def eval(self,w,M):
        v=self.init
        for i in self.order:v=mv(self.mats[i][w[i]],v,M)
        return dot(self.row,v,M)
    def restrict(self,ass):
        return Prog(self.order,{i:(self.mats[i][ass[i]],)*2 if i in ass else self.mats[i] for i in self.order},
                    self.init,self.row)

def combine(terms,coeff,M):
    """All terms here are substitutions into the same ordered program."""
    useful=[(T,c%M) for T,c in zip(terms,coeff) if c%M]
    if not useful:return None
    order=useful[0][0].order
    assert all(T.order==order for T,c in useful)
    dims=[len(T.init) for T,c in useful];r=sum(dims)
    mats={}
    for i in order:
        P=[]
        for b in (0,1):
            A=[[0]*r for _ in range(r)];k=0
            for (T,c),d in zip(useful,dims):
                for x in range(d):
                    for y in range(d):A[k+x][k+y]=T.mats[i][b][x][y]
                k+=d
            P.append(A)
        mats[i]=tuple(P)
    return Prog(order,mats,tuple(v for T,c in useful for v in T.init),
                tuple(c*x%M for T,c in useful for x in T.row))

calls=0;rels=0
def zero(terms,p,s):
    global calls,rels
    calls+=1
    M=p**s
    terms=[T for T in terms if any(T.init) and any(T.row)]
    if not terms:return True
    A,*B=terms
    if not A.order:return sum(dot(T.row,T.init,M) for T in terms)%M==0
    K=[((),A.init)];order=A.order
    for j,i in enumerate(order):
        children=[(pref+(b,),mv(A.mats[i][b],v,M)) for pref,v in K for b in (0,1)]
        U=prune(children,p,s)
        assert len(U)<=len(A.init)
        if B:
            for pref,v in children:
                d=solve([a for _,a in U],v,p,s)
                assert d is not None
                rels+=1
                prs=[pref]+[q for q,_ in U]
                coeff=[1]+[-x for x in d]
                nxt=[]
                for T in B:
                    restricted=[T.restrict(dict(zip(order[:j+1],q))) for q in prs]
                    expr=combine(restricted,coeff,M)
                    if expr is not None:nxt.append(expr)
                if not zero(nxt,p,s):return False
        K=U
    return all(sum(T.eval(dict(zip(order,w)),M) for T in terms)%M==0 for w,v in K)

def witness(terms,p,s):
    if zero(terms,p,s):return None
    order=terms[0].order;ass={}
    for i in order:
        a=ass|{i:0}
        if zero([T.restrict(a) for T in terms],p,s):ass[i]=1
        else:ass[i]=0
    assert sum(T.eval(ass,p**s) for T in terms)%(p**s)!=0
    return ass

rng=random.Random(2518)
def randomprog(n,r,M):
    order=list(range(n));rng.shuffle(order);order=tuple(order)
    mats={i:tuple([[rng.randrange(M) for j in range(r)] for k in range(r)] for b in range(2)) for i in order}
    return Prog(order,mats,tuple(rng.randrange(M) for i in range(r)),tuple(rng.randrange(M) for i in range(r)))
checks=0
for p,s in ((2,1),(2,2),(2,4),(3,2)):
    M=p**s
    for c in (1,2,3):
        for _ in range(5):
            n=3;terms=[randomprog(n,(1 if c>=3 else 2),M) for j in range(c)]
            expected=all(sum(T.eval(w,M) for T in terms)%M==0 for w in product((0,1),repeat=n))
            assert zero(terms,p,s)==expected
            W=witness(terms,p,s);assert (W is None)==expected
            checks+=1
    # mixed-order cancellation including values all divisible by p
    A=randomprog(3,1,M)
    A=Prog(A.order,A.mats,(p**(s-1),),A.row)
    B=Prog(tuple(reversed(A.order)),A.mats,A.init,tuple(-x%M for x in A.row))
    assert zero([A,B],p,s);checks+=1
print("mixed-order exact finite identities and witness searches",checks)

# Literal historical clause-satisfaction automata plus cancelling
# scalar terms in different orders; coefficients at original precision.
raw=0;certs=0
for n in (2,3):
    Fset=[(((0,0),),((0,1),)),(((0,1),(1,0)),),(((0,1),),((1,0),))]
    for F in Fset:
        F=F+(((n-1,0),(n-1,1)),)
        marked=bytes(Q.mark(Q.N.encode_formula(F)))
        for s in (2,3):
            p=2;M=2**s;scale=2**(s-1);r=2**len(F)
            mats={}
            for i in range(n):
                P=[]
                for b in (0,1):
                    mask=sum(1<<j for j,cl in enumerate(F) if (i,b) in cl)
                    A=[[0]*r for _ in range(r)]
                    for j in range(r):A[j|mask][j]=1
                    P.append(A)
                mats[i]=tuple(P)
            T=Prog(tuple(range(n)),mats,(scale,)+(0,)*(r-1),(0,)*(r-1)+(1,))
            S=randomprog(n,1,M)
            Sneg=Prog(tuple(reversed(S.order)),S.mats,S.init,tuple(-x%M for x in S.row))
            terms=[T,S,Sneg]
            vals=[]
            for w in product((0,1),repeat=n):
                v=bool(Q.val(marked,bytes(Q.mark(w))));vals.append(v)
                assert sum(A.eval(w,M) for A in terms)%M==scale*int(v)
                raw+=1
            # F whose support exists fails zero; obtain a witness under
            # complete cancellation of the unrelated mixed-order terms.
            assert zero(terms,p,s)==(not any(vals))
            W=witness(terms,p,s)
            if W is not None:assert Q.val(marked,bytes(Q.mark([W[i] for i in range(n)])))
            certs+=1
print("literal historical Val entries",raw,"exact mixed-order SAT/UNSAT witness tests",certs)
print("recursive zero checks",calls,"paid dependency checks",rels)
