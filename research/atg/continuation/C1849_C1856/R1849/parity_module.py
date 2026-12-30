"""Exact parity-filtered labelled module search over actual residue networks.
HNF (SymPy) finite controls; production polytime bit algorithm as ROOT1847."""
from itertools import product
from collections import defaultdict
from functools import cache
from math import gcd
from random import Random
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form
from pathlib import Path
import importlib.util,sys
rng=Random(1849)
def bits(n): return product((0,1),repeat=n)
def par(x): return x.bit_count()&1
def add(B,v):
    u=v
    while u:
        j=u.bit_length()-1
        if j in B:u^=B[j]
        else:B[j]=u;return True
    return False
def inspan(B,v):
    while v:
        j=v.bit_length()-1
        if j not in B:return False
        v^=B[j]
    return True
def orth(B,n):
    out=[]
    for j in range(n):
        if j in B:continue
        z=1<<j
        for p in sorted(B):
            if par(B[p]&z):z|=1<<p
        assert all(not par(v&z) for v in B.values())
        out.append(z)
    assert len(out)+len(B)==n
    return out
def lift(x,obs):
    return 1+sum(x[i]<<(j+1) for j,i in enumerate(obs))
class Network:
    def __init__(self,q,edges,scopes,tree,tab):
        self.q=q;self.edges=edges;self.scopes=scopes;self.tree=tree;self.tab=tab
        self.n=len(scopes)
        self.inc=[tuple(e for e,(u,v) in enumerate(edges) if i in (u,v)) for i in range(self.n)]
        self.obs=tuple(sorted(set().union(*map(set,scopes))))
        self.owner={a:min(i for i,v in enumerate(scopes) if a in v) for a in self.obs}
        self.calls=0;self.joins=0;self.modadd=0
    @staticmethod
    @cache
    def coords(k):return tuple(bits(k))
    @cache
    def info(self,S):
        X=set().union(*(set(self.scopes[i]) for i in S))
        O=set().union(*(set(self.scopes[i]) for i in set(range(self.n))-set(S)))
        E=tuple(i for i,(u,v) in enumerate(self.edges) if (u in S)!=(v in S))
        J=tuple(i for i,(u,v) in enumerate(self.edges) if u in S and v in S)
        return tuple(sorted(X)),tuple(sorted(X&O)),E,J
    def brute(self,S,x):
        _,_,E,J=self.info(S);out=[]
        for a in self.coords(len(E)):
            val=0
            for b in self.coords(len(J)):
                w=dict(zip(E,a))|dict(zip(J,b));p=1
                for i in S:p=p*self.tab[i][tuple(x[j] for j in self.scopes[i]),tuple(w[e] for e in self.inc[i])]%self.q
                val=(val+p)%self.q
            out.append(val)
        return tuple(out)
    def contract(self,Ea,Eb,E,va,vb):
        shared=set(Ea)&set(Eb);ix={a:i for i,a in enumerate(self.coords(len(E)))}
        out=[0]*len(ix)
        for i,a in enumerate(self.coords(len(Ea))):
            da=dict(zip(Ea,a))
            for j,b in enumerate(self.coords(len(Eb))):
                db=dict(zip(Eb,b))
                if any(da[e]!=db[e] for e in shared):continue
                both=da|db;idx=ix[tuple(both[e] for e in E)]
                out[idx]=(out[idx]+va[i]*vb[j])%self.q
        return tuple(out)
    def search(self,filters,pins={}):
        # (lambda,rhs) acts on (1,label); distribute variable terms only.
        masks=[v>>1 for v,b in filters]
        target=sum((b^(v&1))<<i for i,(v,b) in enumerate(filters))
        owner=self.owner;q=self.q;obs=self.obs
        def build(t):
            if isinstance(t,int):
                S=(t,);V,I,E,_=self.info(S);C=[]
                for z in bits(len(V)):
                    x=dict(zip(V,z))
                    if any(x[j]!=b for j,b in pins.items() if owner[j]==t):continue
                    u=sum(x[j]<<i for i,j in enumerate(obs) if owner[j]==t)
                    tag=sum(par(m&u)<<i for i,m in enumerate(masks))
                    C.append((x,self.brute(S,x),tag))
            else:
                Sa,Ra=build(t[0]);Sb,Rb=build(t[1]);S=tuple(sorted(Sa+Sb))
                V,I,E,_=self.info(S);Ea=self.info(Sa)[2];Eb=self.info(Sb)[2];C=[]
                for a,va,pa in Ra:
                    for b,vb,pb in Rb:
                        if any(a[j]!=b[j] for j in a.keys()&b.keys()):continue
                        C.append((a|b,self.contract(Ea,Eb,E,va,vb),pa^pb));self.joins+=1
            D=2**len(E);rows=[];G=defaultdict(list);H={}
            for x,v,tag in C:
                assert v==self.brute(S,x)
                u=sum(x[j]<<i for i,j in enumerate(obs) if owner[j] in S)
                assert tag==sum(par(m&u)<<i for i,m in enumerate(masks))
                group=(tuple(x[j] for j in I),tag)
                if D==1:
                    h=H.get(group,q)
                    if v[0]%h==0:continue
                    H[group]=gcd(h,v[0])
                else:
                    inv=H.get(group)
                    if inv is None:inv=eye(D)/q
                    if all(a.q==1 for a in inv*Matrix(v)):continue
                    cols=G[group]+[v]
                    H[group]=hermite_normal_form(Matrix(cols).T.row_join(q*eye(D))).inv()
                G[group].append(v); rows.append((x,v,tag));self.modadd+=1
            return S,rows
        self.calls+=1;S,rows=build(self.tree)
        for x,v,p in rows:
            if p==target and v[0]:
                u=lift(x,obs)
                assert all(par(a&u)==b for a,b in filters)
                assert all(x[j]==b for j,b in pins.items())
                return x
        return None
    def hull(self,filters=[],pins={}):
        B={}
        while True:
            for lam in orth(B,len(self.obs)+1):
                y=self.search(filters+[(lam,1)],pins)
                if y is not None:
                    assert add(B,lift(y,self.obs))
                    break
            else:return B
    def brute_labels(self,filters=[],pins={}):
        out=set()
        for vals in bits(len(self.obs)):
            x=dict(zip(self.obs,vals));u=lift(x,self.obs)
            if any(x[j]!=b for j,b in pins.items()):continue
            if all(par(a&u)==b for a,b in filters) and self.brute(tuple(range(self.n)),x)!=(0,):
                out.add(u)
        return out

def randomnet(q):
    edges=((0,1),(0,2),(1,2));scopes=((0,1),(1,2),(0,2));tree=((0,1),2)
    tab=[]
    for v in range(3):
        tab.append({(a,b):rng.randrange(q) for a in bits(2) for b in bits(2)})
    return Network(q,edges,scopes,tree,tab)
tests=0;nonunit=0;calls=joins=adds=0
for q in (4,6,8,9,12):
    for rep in range(4):
        N=randomnet(q)
        for trial in range(4):
            filters=[(rng.randrange(16),rng.randrange(2)) for _ in range(trial)]
            pins={} if trial%2==0 else {rng.randrange(3):rng.randrange(2)}
            actual=N.brute_labels(filters,pins)
            B=N.hull(filters,pins);expected={}
            for u in actual:add(expected,u)
            assert len(B)==len(expected)
            assert all(inspan(B,v) for v in expected.values())
            for u in actual:
                x={i:u>>(i+1)&1 for i in range(3)}
                f=N.brute((0,1,2),x)[0]
                if gcd(f,q)>1:nonunit+=1
            tests+=1
        calls+=N.calls;joins+=N.joins;adds+=N.modadd
print('actual modular network hull checks',tests,'nonunit scalar labels',nonunit,'search calls',calls,'checked joins',joins,'strict module additions',adds)

def gate(q,obs,pred):
    # Explicit factor of actual status bits, deliberately nonunit scalar.
    table={(a,()):2 if pred(dict(zip(obs,a))) else 0 for a in bits(len(obs))}
    return Network(q,(),(obs,),0,[table])

def support_rows(B,J):
    outside=~(1+sum(1<<(j+1) for j in J))
    piv={};ker=[]
    for v in B.values():
        while v&outside:
            j=(v&outside).bit_length()-1
            if j in piv:v^=piv[j]
            else:piv[j]=v;break
        if not v&outside and v:
            ker.append((v&1)+sum(((v>>(j+1))&1)<<(k+1) for k,j in enumerate(J)))
    return ker

def embed(v,J):return (v&1)+sum((v>>(k+1)&1)<<(j+1) for k,j in enumerate(J))
def learn_global(E,nets,n,budget=8):
    sizes=[]; rounds=0
    while True:
        before=len(E)
        for N in nets:
            J=N.obs
            filters=[(r,0) for r in support_rows(E,J)[:budget]]
            pins={}
            for i in J:
                if inspan(E,1<<(i+1)):pins[i]=0
                if inspan(E,(1<<(i+1))|1):
                    assert i not in pins; pins[i]=1
            B=N.hull(filters,pins);assert B # actual true tuple covered
            for row in orth(B,len(J)+1):add(E,embed(row,J))
        rounds+=1;sizes.append(len(E))
        if len(E)==before:break
    return sizes,rounds
# Actual abstract-gate graph x=y, z=x AND y, r=z XOR x.
andnet=gate(8,(1,2,3),lambda x:x[3]==x[1]*x[2])
xornet=gate(8,(0,1,3),lambda x:x[0]==(x[3]^x[1]))
E={}
add(E,(1<<2)|(1<<3)) # x=y
for N in (andnet,xornet):
    B=N.hull()
    for row in orth(B,len(N.obs)+1):add(E,embed(row,N.obs))
assert not inspan(E,2) and not inspan(E,3) # static hull doesn't pin root
size,rounds=learn_global(E,(andnet,xornet),4)
assert inspan(E,2) and not inspan(E,4) and not inspan(E,5)
print('actual nonunit nonlinear cycle affine ranks',size,'rounds',rounds,'root=0, x unpinned')

# Pinned raw signed-certificate controls. Fixture only: all assignments to
# small base G_i checked by explicit false-clause table for negative branch.
src=Path(__file__).resolve().parents[2]/"C1505_C1512"/"A1510"/"closure2sat.py"
sp=importlib.util.spec_from_file_location("r1849_raw",src)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
def width(g):return 1+max((i for c in g for i,_ in c),default=-1)
def truth(c,x):return any(x[i]==b for i,b in c)
def raw_status(cnfs,operation):
    n=len(cnfs);cur=n;clauses=[];lift={};s=[]
    for i,g in enumerate(cnfs):
        raw=A.encode(g);v=width(g);aa=list(bits(v));sats=[x for x in aa if A.verify(raw,A.mark(x))]
        s.append(bool(sats));lift[i]=int(bool(sats));off=cur;cur+=v
        for c in g:clauses.append(((i,0),)+tuple((off+j,b) for j,b in c))
        for j,b in enumerate(sats[0] if sats else (0,)*v):lift[off+j]=b
        for a in aa:
            select=[];valid=[]
            for c in g:
                z=cur;cur+=1;lift[z]=0;select.append((z,1))
                if truth(c,a):clauses.append(((i,1),(z,0)))
                else:valid.append(z)
            clauses.append(((i,1),)+tuple(select))
            if not sats:assert valid;lift[valid[0]]=1
    for u in bits(n):
        if not operation(u):clauses.append(tuple((j,1-b) for j,b in enumerate(u)))
    raw=A.encode(tuple(clauses));w=A.mark(tuple(lift[j] for j in range(cur)))
    return raw,w,s
checks=rawbits=zero=one=0
for _ in range(100):
    # G' adds a fresh tautology on existing or new bit, hence same actual status.
    G=tuple(tuple((j,rng.randrange(2)) for j in rng.sample(range(2),rng.randrange(3))) for _ in range(rng.randrange(1,5)))
    name=max(0,width(G)-1);Gp=G+(((name,0),(name,1)),)
    for op in (lambda u:u[0] and u[1],lambda u:(u[0] and u[1])^u[0]):
        F,w,s=raw_status((G,Gp),op)
        assert s[0]==s[1]
        assert A.verify(F,w)==bool(op(s))
        checks+=1;rawbits+=len(F);one+=int(bool(op(s)));zero+=1-int(bool(op(s)))
print('pinned raw actual status-circuit fixtures',checks,'verified witness',one,'truth-vector rejections',zero,'raw bits',rawbits)
