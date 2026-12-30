"""Fixed full-tree annotations, Boolean signed table (NO exact counts).
Inactive future clauses retain all boundary/coordinate wires but impose no
condition. Actual witness lift and actual ER->EF selected refutations."""
from pathlib import Path
from itertools import product
import sys,random
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/D2538'))
import ef_signed as E
N=E.N;S=N.S;SP=N.SP
def combo(vs,v):
    c=SP.linear_combo(vs,v)
    assert c is not None
    return c
def xor(vs,c):return SP.xor_combo(vs,c)
def mul(M,x):return sum(S.dot(row,x)<<i for i,row in enumerate(M))
def comp(A,B):return tuple(xor(B,row) for row in A)
def ident(n):return tuple(1<<i for i in range(n))
def rightinv(A,d):
    cols=[]
    for j in range(len(A)):
        z=S.evaluator(A,tuple(int(i==j) for i in range(len(A))),d)
        assert z is not None;cols.append(z)
    return tuple(sum(((z>>i)&1)<<j for j,z in enumerate(cols)) for i in range(d))
def mkstate(x,n):return tuple(x>>i&1 for i in range(n))

class Annotation:
    def __init__(self,t,F,d,outside,B):
        self.t=t;self.U=S.tree_span(t,F,d);self.W=S.span_inter(self.U,outside,d)
        assert (1<<len(self.W))<=B
        self.R=tuple(combo(self.U,v) for v in self.W)
        assert tuple(xor(self.U,r) for r in self.R)==self.W
        self.Y=rightinv(self.R,len(self.U))
        assert comp(self.R,self.Y)==ident(len(self.W))
        self.states=list(product((0,1),repeat=len(self.W)))
        if isinstance(t,int):
            self.children=None
            self.flat=F[t];self.L=tuple(combo(self.U,v) for v,b in self.flat)
            self.b=tuple(b for v,b in self.flat)
            self.leaf={}
            # Precompute active-leaf proof/witness table independently of prefix.
            for s in self.states:
                a=sum(x<<j for j,x in enumerate(s));eq=list(zip(self.R,s))
                y=None
                for v,b in zip(self.L,self.b):
                    z=S.evaluator(self.R+(v,),s+(1-b,),len(self.U))
                    if z is not None:y=z;break
                if y is not None:self.leaf[s]=('pos',y)
                else:
                    cs=tuple(combo(self.R,v) for v in self.L)
                    assert tuple(S.dot(c,a) for c in cs)==self.b
                    self.leaf[s]=('neg',cs)
            return
        l,r=t;Lu=S.tree_span(l,F,d);Ru=S.tree_span(r,F,d)
        self.children=(Annotation(l,F,d,S.basis(outside+Ru,d),B),Annotation(r,F,d,S.basis(outside+Lu,d),B))
        a,b=self.children
        self.A=tuple(combo(self.U,v) for v in a.U);self.B=tuple(combo(self.U,v) for v in b.U)
        self.J=S.span_inter(a.U,b.U,d)
        self.Da=tuple(combo(a.W,v) for v in self.J);self.Db=tuple(combo(b.W,v) for v in self.J)
        self.G=tuple(combo(a.U+b.U,v) for v in self.U)
        self.C=tuple(combo(a.W+b.W,v) for v in self.W)
        # Matrix witness identities: child restrictions of glued vector differ
        # from original child values only by combinations of J mismatch.
        da=comp(self.Da,a.R);db=comp(self.Db,b.R);la=len(a.U)
        self.delta=tuple(x|(y<<la) for x,y in zip(da,db))
        targets=ident(len(a.U)+len(b.U));rows=comp(self.A,self.G)+comp(self.B,self.G)
        self.K=tuple(combo(self.delta,x^y) for x,y in zip(rows,targets))
        # Actual parent boundary obtained from the two child restrictions.
        abW=comp(a.R,self.A)+comp(b.R,self.B)
        assert comp(self.C,abW)==self.R

def verify(A,F,d,outside,B):
    U=S.tree_span(A.t,F,d);W=S.span_inter(U,outside,d)
    assert (A.U,A.W)==(U,W) and 1<<len(W)<=B
    assert tuple(xor(U,r) for r in A.R)==W
    assert comp(A.R,A.Y)==ident(len(W))
    assert A.states==list(product((0,1),repeat=len(W)))
    if A.children is None:
        assert A.flat==F[A.t]
        assert tuple(xor(U,r) for r in A.L)==tuple(v for v,b in A.flat)
        assert A.b==tuple(b for v,b in A.flat)
        assert set(A.leaf)==set(A.states)
        for s,(tag,data) in A.leaf.items():
            a=sum(x<<j for j,x in enumerate(s))
            if tag=='pos':
                assert 0<=data<1<<len(U)
                assert mul(A.R,data)==a and any(S.dot(v,data)!=b for v,b in zip(A.L,A.b))
            else:
                assert tag=='neg' and tuple(xor(A.R,k) for k in data)==A.L
                assert tuple(S.dot(k,a) for k in data)==A.b
        return
    l,r=A.children
    assert (l.t,r.t)==A.t
    verify(l,F,d,S.basis(outside+r.U,d),B);verify(r,F,d,S.basis(outside+l.U,d),B)
    assert tuple(xor(U,i) for i in A.A)==l.U and tuple(xor(U,i) for i in A.B)==r.U
    assert tuple(xor(l.W,i) for i in A.Da)==A.J
    assert tuple(xor(r.W,i) for i in A.Db)==A.J
    assert tuple(xor(l.U+r.U,i) for i in A.G)==U
    assert tuple(xor(l.W+r.W,i) for i in A.C)==W
    assert A.J==S.span_inter(l.U,r.U,d)
    da=comp(A.Da,l.R);db=comp(A.Db,r.R)
    assert A.delta==tuple(x|(y<<len(l.U)) for x,y in zip(da,db))
    assert tuple(x^y for x,y in zip(comp(A.A,A.G)+comp(A.B,A.G),ident(len(l.U)+len(r.U))))==comp(A.K,A.delta)
    assert comp(A.C,comp(l.R,A.A)+comp(r.R,A.B))==A.R

def verify_local(A,F,d,B):
    """Only local literal coefficient/matrix identities, NO elimination,
    NO span/rank/intersection recomputation; enough for signed table proof."""
    U,W=A.U,A.W
    assert all(type(v)==int and 0<=v<1<<d for v in U+W)
    assert len(A.R)==len(W) and 1<<len(W)<=B
    assert tuple(xor(U,r) for r in A.R)==W
    assert len(A.Y)==len(U) and all(0<=v<1<<len(W) for v in A.Y)
    assert comp(A.R,A.Y)==ident(len(W))
    assert A.states==list(product((0,1),repeat=len(W)))
    if A.children is None:
        assert isinstance(A.t,int) and 0<=A.t<len(F)
        assert A.flat==F[A.t]
        assert tuple(xor(U,r) for r in A.L)==tuple(v for v,b in A.flat)
        assert A.b==tuple(b for v,b in A.flat)
        assert set(A.leaf)==set(A.states)
        for s,(tag,data) in A.leaf.items():
            a=sum(x<<j for j,x in enumerate(s))
            if tag=='pos':
                assert 0<=data<1<<len(U)
                assert mul(A.R,data)==a and any(S.dot(v,data)!=b for v,b in zip(A.L,A.b))
            else:
                assert tag=='neg' and tuple(xor(A.R,k) for k in data)==A.L
                assert tuple(S.dot(k,a) for k in data)==A.b
        return
    l,r=A.children;assert A.t==(l.t,r.t)
    verify_local(l,F,d,B);verify_local(r,F,d,B)
    assert tuple(xor(U,i) for i in A.A)==l.U and tuple(xor(U,i) for i in A.B)==r.U
    # J need not be shown to be complete intersection; these two exact
    # shared form maps and correction identity are sufficient.
    assert tuple(xor(l.W,i) for i in A.Da)==A.J
    assert tuple(xor(r.W,i) for i in A.Db)==A.J
    assert tuple(xor(l.U+r.U,i) for i in A.G)==U
    assert tuple(xor(l.W+r.W,i) for i in A.C)==W
    da=comp(A.Da,l.R);db=comp(A.Db,r.R)
    assert A.delta==tuple(x|(y<<len(l.U)) for x,y in zip(da,db))
    assert tuple(x^y for x,y in zip(comp(A.A,A.G)+comp(A.B,A.G),ident(len(l.U)+len(r.U))))==comp(A.K,A.delta)
    assert comp(A.C,comp(l.R,A.A)+comp(r.R,A.B))==A.R

class Table:
    def __init__(self,A,prefix,C):
        self.A=A;self.U=A.U;self.W=A.W;self.states=A.states
        self.children=None;self.values={};self.count={} # Boolean flags ONLY.
        if A.children is None:
            self.flat=A.flat;self.clause=C[A.t]
            for s in A.states:
                a=sum(x<<j for j,x in enumerate(s))
                if A.t>=prefix:self.values[s]=mul(A.Y,a)
                else:
                    tag,w=A.leaf[s]
                    if tag=='pos':self.values[s]=w
                self.count[s]=int(s in self.values)
            return
        l,r=A.children;L,R=Table(l,prefix,C),Table(r,prefix,C);self.children=(L,R)
        for a,ya in L.values.items():
            aa=sum(x<<j for j,x in enumerate(a))
            for b,yb in R.values.items():
                bb=sum(x<<j for j,x in enumerate(b))
                if mul(A.Da,aa)!=mul(A.Db,bb):continue
                s=mkstate(mul(A.C,aa|(bb<<len(l.W))),len(A.W))
                pair=ya|(yb<<len(l.U))
                assert mul(A.delta,pair)==0
                y=mul(A.G,pair)
                assert mul(A.A,y)==ya and mul(A.B,y)==yb
                assert mkstate(mul(A.R,y),len(A.W))==s
                self.values.setdefault(s,y)
        self.count={s:int(s in self.values) for s in A.states}

def build(C,rows,n,h,t,B):
    rr,piv=S.projection(rows,n,h);assert rr is not None
    d,forms=S.parametrize(rr,piv,n);F=SP.flats_literal(C,forms)
    A=Annotation(t,F,d,(),B);verify(A,F,d,(),B);verify_local(A,F,d,B)
    Z=rightinv(A.U,d)
    assert comp(A.U,Z)==ident(len(A.U))
    return rr,piv,d,forms,A,Z
def signed_prefix(C,rows,n,h,annotation,i):
    rr,piv,d,forms,A,Z=annotation
    F,groups=N.formulas(C[:i],rows,n,h);raw=N.raw(F)
    tab=Table(A,i,C)
    if tab.count[()]:
        z=mul(Z,tab.values[()]);full,w,k=S.lift(C[:i],rows,n,h,rr,piv,z)
        assert raw==w
        return raw,0,bytes(S.ctx['Q'].mark(tuple(full>>j&1 for j in range(k))))
    if N.width(F)==0:
        er=N.encode_proof([],F.index(()))
    else:
        er0=N.ER(N.signed(F),N.width(F));P=N.OccurrenceProof(er0)
        P.source(groups);free=[j for j in range(n) if j not in piv]
        lift=P.map_core(rows,n,forms,free)
        term=P.table(tab,lift,None,forms)
        proof,k=N.expand(er0,term);er=N.encode_proof(proof,k)
    assert N.check_er_native(raw,er)
    ef=E.convert(raw,er);assert E.check_ef(raw,ef)
    return raw,1,ef

def run():
    rng=random.Random(2546);visits=pos=neg=0
    for _ in range(80):
        n=rng.randrange(1,6);z=rng.randrange(1<<n)
        rows=[(m,S.dot(m,z)) for m in [rng.randrange(1<<n) for _ in range(rng.randrange(5))]]
        C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(n),rng.randrange(n+1))) for _ in range(rng.randrange(1,8))]
        t=S.balanced(list(range(len(C))));anno=build(C,rows,n,0,t,32)
        rr,piv,d,forms,A,Z=anno
        for i in range(len(C)+1):
            tab=Table(A,i,C);visits+=1
            truth=any(all(S.dot(m,x)==b for m,b in rows) and S.eval_cnf(C[:i],x) for x in range(1<<n))
            assert bool(tab.count[()])==truth
            if truth:
                z0=mul(Z,tab.values[()]);S.lift(C[:i],rows,n,0,rr,piv,z0);pos+=1
            else:neg+=1
    print('PASS fixed full annotation verified both via exact spans and elimination-free local matrix identities; Boolean (NO counts) prefixes',visits,'actual positive Val',pos,'negative independent truth',neg,flush=True)
    C=[((0,1),(1,1)),((0,1),(1,0)),((0,0),(2,1)),((0,0),(2,0)),((0,1),)]
    rows=[];t=((0,1),(2,(3,4)));anno=build(C,rows,3,0,t,8)
    A=anno[4];F=SP.flats_literal(C,anno[3]);old=A.G
    A.G=(old[0]^1,)+old[1:]
    try:verify_local(A,F,3,8)
    except AssertionError:pass
    else:raise AssertionError('tampered glue accepted')
    A.G=old;verify_local(A,F,3,8)
    print('Tampered local glue rejected; common annotation restored',flush=True)
    for i in range(6):
        r=signed_prefix(C,rows,3,0,anno,i)
        assert r[1]==int(i>=4)
        assert S.ctx['Q'].val(r[0],r[2]) if not r[1] else E.check_ef(r[0],r[2])
        print('literal shared fixed tree prefix',i,'actual tag',r[1],'raw bits',len(r[0]),'witness/EF bits',len(r[2]),flush=True)
if __name__=='__main__':run()
