"""Real adaptive KPT reply source: old literal Boolean DAG bytes and raw CNF."""
import sys,random
from pathlib import Path
from itertools import product
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw,parse_raw
# Load exact archived gate evaluator in its own module (avoid filename collision).
import importlib.util
spec=importlib.util.spec_from_file_location('gate2559',BASE/'C2553_C2560/ROOT2559/controls.py')
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
def num(w):return sum(b<<i for i,b in enumerate(w))
def sat(F,w):return all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in F)
def val(raw_word,a):
    F=parse_raw(raw_word)
    return bool(a) and a[-1]==1 and len(a)-1==max((abs(l) for c in F for l in c),default=0) and sat(F,a[:-1])
class Builder:
    def __init__(self,N):
        self.N=N;self.g=[]
        self.zero=self.gate(0,0,0);self.one=self.gate(1,self.zero,self.zero)
    def gate(self,op,a,b):i=self.N+len(self.g);self.g.append((op,a,b));return i
    def neg(self,a):return self.gate(1,a,a)
    def all(self,arr):
        u=self.one
        for v in arr:u=self.gate(2,u,v)
        return u
    def any(self,arr):
        u=self.zero
        for v in arr:u=self.gate(3,u,v)
        return u
    def code(self,out):return G.code(self.N,self.g,out)
def D_code(w):
    m=len(w);n=m+1;B=Builder(n+m)
    eq=B.all([n+i if b else B.neg(n+i) for i,b in enumerate(w)])
    neq=B.any([B.neg(0)]+[B.neg(i+1) if b else i+1 for i,b in enumerate(w)])
    return B.code(B.gate(2,eq,neq))
def D_raw(w):
    m=len(w);n=m+1
    return raw([frozenset([(n+i+1)*(1 if b else -1)]) for i,b in enumerate(w)]
        +[frozenset([-1]+[(i+2)*(-1 if b else 1) for i,b in enumerate(w)]),
          frozenset([2*m+1,-(2*m+1)])])
def Dcanon_code(w):
    m=len(w);n=m+1;B=Builder(n+m)
    zero=B.all([B.neg(n+i) for i in range(m)])
    neq=B.any([B.neg(0)]+[B.neg(i+1) if b else i+1 for i,b in enumerate(w)])
    return B.code(B.gate(2,zero,neq))
def eval_code(c,w):
    n,g,o=G.parse(c);assert len(w)==n
    return bool(G.truth_row(c,num(w),len(g))[o])
rows=checks=rounds=rankcols=0
for m in range(0,6):
    W=list(product((0,1),repeat=m));n=m+1;X=list(product((0,1),repeat=n))
    diag=[]
    for w in W:
        d=D_code(w);can=Dcanon_code(w);r=D_raw(w)
        assert len(G.parse(d)[1])<=4*m+5
        x0=(0,)*n;x1=(1,)+w
        legal=[]
        for z in W:
            v=eval_code(d,x0+z)
            assert v==val(r,x0+z+(1,))==(z==w)
            if v:legal.append(z)
            assert not eval_code(d,x1+z) and not val(r,x1+z+(1,))
            checks+=2
        assert legal==[w]
        # Teacher's forced reply z selects second Student input.
        z=legal[0];assert (1,)+z==x1
        assert all(not eval_code(d,(1,)+z+q) for q in W)
        # Check actual pointwise semantics and row-dependent selected reply lift.
        for x in X:
            orig=any(eval_code(d,x+z) for z in W)
            canon=any(eval_code(can,x+z) for z in W)
            assert orig==canon==(x!=x1)
            checks+=1
        cle=[z for z in W if eval_code(can,x0+z)]
        assert cle==[(0,)*m]
        assert eval_code(d,x0+w) # native row-dependent witness lift
        diag.append([int(z in legal) for z in W])
        rounds+=1;rows+=1
    assert all(diag[i][j]==(i==j) for i in range(len(W)) for j in range(len(W)))
    rankcols+=len(W)
print('actual adaptive rows',rows,'two-round complete games',rounds,'literal gate/raw/semantic checks',checks,'forced distinct generator columns',rankcols)
# Arbitrary literal F challenge rows, actual D_F code with a public input
# ignored and a common fixed witness suffix padding. The circuit direct
# evaluator uses original parsed clauses, not a SAT oracle.
def D_F(F,N,K):
    B=Builder(N+K);v=max((abs(l) for c in F for l in c),default=0)
    assert v<=K
    cs=[B.any([N+abs(l)-1 if l>0 else B.neg(N+abs(l)-1) for l in c]) for c in F]
    cs += [B.neg(N+i) for i in range(v,K)]
    return B.code(B.all(cs))
rng=random.Random(2628);pairs=0;pos=0
for j in range(120):
    F=[frozenset(rng.choice([-1,1])*rng.randint(1,4) for _ in range(rng.randrange(4))) for q in range(rng.randrange(7))]
    r=raw(F);v=max((abs(l) for c in F for l in c),default=0);K=4;N=max(2,len(r))
    d=D_F(F,N,K);x=(0,)*N
    # C=constant 1 at this actual point; invalid universal claim iff F SAT.
    replies=[]
    for z in product((0,1),repeat=K):
        actual=eval_code(d,x+z)
        original=val(r,z[:v]+(1,)) and not any(z[v:])
        assert actual==original
        if actual:replies.append(z)
        pairs+=1
    if replies:pos+=1
    assert bool(replies)==any(val(r,z+(1,)) for z in product((0,1),repeat=v))
print('actual arbitrary F teacher rows',120,'positive rows',pos,'literal D_F reply checks',pairs)
