"""Literal one-interface mixed BTS family; actual raw restrictions and PC proof checks."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2009_C2016/G2012')]
import outer as V
def raw(cs):return V.mark(V.N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in cs)))
def canon(c):return tuple(sorted(set(c)))
def norm(cs):return sorted(set(map(canon,cs)))
def restrict(cs,a):
    return norm(tuple(l for l in c if abs(l) not in a) for c in cs
        if not any(abs(l) in a and a[abs(l)]==(l>0) for l in c))
def sat(cs,a):return all(any(bool(a[abs(l)])==(l>0) for l in c) for c in cs)
def cycle(n):return [(i,(i+1)%n) for i in range(n)]
def graph2(n,start):
    edges=cycle(n);ids={e:start+i for i,e in enumerate(edges)}
    return (n,edges,ids)
def graph3(n,start):
    edges=cycle(n);arcs=[(a,b) for e in edges for a,b in (e,e[::-1])]
    ids={(e,r):start+3*i+r for i,e in enumerate(arcs) for r in range(3)}
    return (n,edges,ids)
def make2(G,interface=True):
    n,edges,ids=G;rows=[];blocks=[]
    for v in range(n):
        scope=[ids[e] for e in edges if v in e]
        loc=scope+([1] if interface and v==0 else [])
        clauses=[]
        for a in itertools.product((0,1),repeat=len(loc)):
            target=1-a[-1] if interface and v==0 else 1
            if sum(a[:len(scope)])%2!=target:
                clauses.append(canon(-q if b else q for q,b in zip(loc,a)))
        blocks.append((scope,clauses));rows.extend(clauses)
    return norm(rows),blocks
def make3(G,interface=True):
    n,edges,ids=G;arcs=sorted({e for e,r in ids})
    ds={};rows=[];vertex=[];pair=[]
    for e in arcs:
        vv=[ids[e,r] for r in range(3)]
        ds[e]=[tuple(vv)]+[(-a,-b) for a,b in itertools.combinations(vv,2)]
        rows+=ds[e]
    for e in edges:
        rev=e[::-1]
        C=[(-ids[e,i],-ids[rev,j]) for i in range(3) for j in range(3) if (i+j)%3]
        rows+=C;pair.append((e,C+ds[e]+ds[rev]))
    for v in range(n):
        out=[e for e in arcs if e[0]==v];C=[]
        for r in itertools.product(range(3),repeat=len(out)):
            if interface and v==0:
                for s in (0,1):
                    if sum(r)%3!=s:C.append(tuple([1 if s==0 else -1]+[-ids[e,i] for e,i in zip(out,r)]))
            elif sum(r)%3!=1:C.append(tuple(-ids[e,i] for e,i in zip(out,r)))
        rows+=C;vertex.append((out,C+[c for e in out for c in ds[e]]))
    return norm(rows),vertex,pair
# Deterministic connected cycle flow witness: use spanning path, last edge0.
# value on i->i+1 is cumulative charge of vertices 0..i.
def flow(n,p,charges):
    assert sum(charges)%p==0
    return {(i,(i+1)%n):sum(charges[:i+1])%p for i in range(n)}
G2=graph2(3,2);G3=graph3(4,5)
F2,_=make2(G2);F3,_,_=make3(G3);F=norm(F2+F3)
n2,e2,id2=G2;n3,e3,id3=G3
a2={1:1};a2.update({id2[e]:v for e,v in flow(n2,2,[0]+[1]*(n2-1)).items()})
a3={1:0};f3=flow(n3,3,[0]+[1]*(n3-1))
for e,v in f3.items():
    for r in range(3):a3[id3[e,r]]=int(v==r);a3[id3[e[::-1],r]]=int((-v)%3==r)
def verify_partial_raw(cs,a):
    m=max(abs(l) for c in cs for l in c)
    return V.val(raw(cs),V.mark(tuple(a.get(i,0) for i in range(1,m+1))))
assert verify_partial_raw(F2,a2) and verify_partial_raw(F3,a3)
H2,B2=make2(G2,False);H3,B3,C3=make3(G3,False)
assert restrict(F,a3)==H2 and restrict(F,a2)==H3

# Exact PC certificate with explicit polynomial operations; independently check every line.
def add(a,b,p,ca=1,cb=1):
    z={}
    for pol,c in ((a,ca),(b,cb)):
        for m,v in pol.items():
            t=(z.get(m,0)+c*v)%p
            if t:z[m]=t
            else:z.pop(m,None)
    return z
def mulx(a,x):return {tuple(sorted(m+(x,))):v for m,v in a.items()}
def clause_poly(c,p):
    z={():1}
    for l in c:
        t=mulx(z,abs(l));z=t if l<0 else add(z,t,p,1,-1)
    return z
class PC:
    def __init__(self,F,p):
        self.p=p;self.F=F;self.lines=[];self.rec=[];self.idx={}
    def line(self,q,r):
        self.lines.append(q);self.rec.append(r);return len(self.lines)-1
    def ax(self,c):
        c=canon(c);assert c in self.F
        if c not in self.idx:self.idx[c]=self.line(clause_poly(c,self.p),('ax',c))
        return self.idx[c]
    def lin(self,i,j,a=1,b=1):return self.line(add(self.lines[i],self.lines[j],self.p,a,b),('lin',i,j,a,b))
    def mul(self,i,x):return self.line(mulx(self.lines[i],x),('mul',i,x))
    def derive(self,scope,coeff,rhs,local):
        acc=None
        for bits in itertools.product((0,1),repeat=len(scope)):
            env=dict(zip(scope,bits));v=(sum(coeff.get(i,0)*env[i] for i in scope)-rhs)%self.p
            if not v:continue
            c=next(c for c in local if not sat([c],env))
            t=self.ax(c);used={abs(l) for l in c}
            for i in scope:
                if i in used:continue
                z=self.mul(t,i);t=z if env[i] else self.lin(t,z,1,-1)
            acc=self.lin(t,t,v,0) if acc is None else self.lin(acc,t,1,v)
        expected={ (i,):v%self.p for i,v in coeff.items() if v%self.p}
        if rhs%self.p:expected[()]=(-rhs)%self.p
        assert acc is not None and self.lines[acc]==expected
        return acc
    def verify(self):
        old=[]
        for r in self.rec:
            if r[0]=='ax':
                assert r[1] in self.F;q=clause_poly(r[1],self.p)
            elif r[0]=='lin':
                _,i,j,a,b=r;assert max(i,j)<len(old);q=add(old[i],old[j],self.p,a,b)
            else:
                _,i,x=r;assert i<len(old);q=mulx(old[i],x)
            old.append(q)
        assert old==self.lines and old[-1]=={():1}
        return len(old),sum(map(len,old)),max(len(m) for q in old for m in q)
# Branch s=0 -> F2 contradiction. Keep all other F3 clauses in available restricted CNF
# but the certificate uses no private F3 premise.
p2=PC(restrict(F,{1:0}),2);prev=None
for scope,cs in B2:
    t=p2.derive(scope,{i:1 for i in scope},1,cs)
    prev=t if prev is None else p2.lin(prev,t)
assert p2.lines[prev]=={():1};r2=p2.verify()
# Branch s=1 -> F3 contradiction. Sum vertex rows minus reverse-pair rows.
p3=PC(restrict(F,{1:1}),3);prev=None
for out,cs in B3:
    scope=[id3[e,r] for e in out for r in range(3)];coef={id3[e,r]:r for e in out for r in range(3)}
    t=p3.derive(scope,coef,1,cs)
    prev=t if prev is None else p3.lin(prev,t)
for e,cs in C3:
    scope=[id3[arc,r] for arc in (e,e[::-1]) for r in range(3)]
    coef={id3[arc,r]:r for arc in (e,e[::-1]) for r in range(3)}
    t=p3.derive(scope,coef,0,cs);prev=p3.lin(prev,t,1,-1)
assert p3.lines[prev]=={():2}
p3.lin(prev,prev,2,0);r3=p3.verify()
print(f'Actual two raw compatible witnesses; literal restrictions equal all1 hard blocks ({len(H2)} parity / {len(H3)} one-hot clauses); combined raw {len(raw(F))} bits. Depth-one checked mixed PC (lines,monomial size,degree) F2={r2}, F3={r3}.')
