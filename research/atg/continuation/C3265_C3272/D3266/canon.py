"""Exact random-access symbolic canonical CP lift for ROOT3255."""
from pathlib import Path
import sys
from functools import reduce
from operator import and_
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3249_C3256/ROOT3255'))
import power3255 as A
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
U=A.U;ST=A.ST;P=A.P;N=A.N;W=A.W
C0=('const',0);C1=('const',1)
def V(i):return ('var',i)
def digits(v,b,j):
    # Fixed width, big endian (matching kronvec and ROOT3255.flat).
    assert 0<=v<b**j
    out=[]
    for _ in range(j):v,r=divmod(v,b);out.append(r)
    return tuple(reversed(out))

class Plan:
    def __init__(self,raw,j,a=1):
        assert type(j)is int and j>=1 and type(a)is int and a>=1
        self.raw=raw;self.j=j;self.a=a
        self.n0,self.D=U.dag(raw)
        cent,copies,E=ST.normalize(self.D.eqs)
        self.cent=cent;self.copies=copies;self.E=E
        # Map every normalized original/copy/aux variable to ONE source
        # DAG variable, not its formula or all dependent witness bits.
        self.source={v:x for x,v in cent.items()}|dict(copies)
        blocks=[];occ=[[]for _ in self.source]
        for l,(op,w,u,v) in enumerate(E):
            if op=='add':B=((C1,C0,V(u)),(C0,C1,V(v)),(C1,C1,V(w)))
            elif op=='mul':B=((C1,C0,V(w)),(C0,C1,V(u)),(C1,V(v),C0))
            elif op=='eq':B=((C1,C0,V(u)),(C0,C1,C0),(C1,C1,V(w)))
            else:B=((C1,C0,('const',u)),(C0,C1,C0),(C1,C1,V(w)))
            blocks.append(B)
            for i,row in enumerate(B):
                for k,(tag,z) in enumerate(row):
                    if tag=='var':occ[z].append((3*l+i,3*l+k))
        mats=[];aux=[]
        for v,ss in enumerate(occ):
            rs=[r for r,c in ss];cs=[c for r,c in ss]
            mats.append((frozenset(rs),frozenset(cs)))
            if len(ss)>1:
                aux.extend((v,r,frozenset(j for j in cs if j!=c))for r,c in ss)
        for source,r,cs in aux:
            self.source[len(mats)]=self.source[source]
            mats.append((frozenset([r]),cs))
        self.blocks=blocks;self.mats=mats
        self.q=len(mats);self.m=len(E);self.a0=3*self.m;self.c0=self.q+1
        assert self.c0>self.a0
        self.kcore=self.q+2*self.m;self.delta=self.kcore-self.a0
        self.p=self.c0-self.a0+1;self.k0=self.kcore+self.p
        self.s=max(A.safe_scalar(self.k0,self.delta,j),self.delta**a-(self.c0+1),1)
        self.n=self.c0+1+self.s;self.k=self.k0+self.s
        self.N=self.n**j;self.K=self.k**j;self.length=3*self.N*self.K+1
    def source_lit(self,lit):
        t,z=lit
        return lit if t=='const' else V(self.source[z])
    def base_label(self,l,ax,h):
        assert 0<=l<self.k and 0<=h<self.n and 0<=ax<3
        q=self.q;n0=self.a0;c=self.c0
        if l<q:
            if ax<2:return ('const',int(h in self.mats[l][ax]))
            if h==l:return C1
            if h==c-1:return V(self.source[l])
            return C0
        if l<self.kcore:
            ell,t=divmod(l-q,2)
            if ax==2:return ('const',int(h==c-1))
            if h//3!=ell or h>=n0:return C0
            i=h%3
            if ax==0:return self.source_lit(self.blocks[ell][i][t])
            if i==t:return C1
            if i==2:return self.source_lit(self.blocks[ell][t][2])
            return C0
        if l<self.k0:
            return ('const',int(h==(n0+l-self.kcore if ax<2 else c)))
        return ('const',int(h==c+1+l-self.k0))
    def labels(self,i):
        # Marker and off-range exact; return a conjunction of at most j labels.
        if not 0<=i<self.length:raise ValueError
        if i==self.length-1:return (C1,)
        term,r=divmod(i,3*self.N);axis,coord=divmod(r,self.N)
        return tuple(self.base_label(l,axis,h)for l,h in zip(digits(term,self.k,self.j),digits(coord,self.n,self.j)))
    def bit(self,i,sigma):
        return int(all(v if t=='const' else sigma[v] for t,v in self.labels(i)))
    def gate_probe(self,x):
        assert x in self.cent
        # canonical derivative central x and first pure scalar term in all
        # other Kronecker copies: actual third factor h=c0-1 for x.
        term=A.flat((self.cent[x],)+(self.k0,)*(self.j-1),self.k)
        coord=A.flat((self.c0-1,)+(self.c0+1,)*(self.j-1),self.n)
        return term*3*self.N+2*self.N+coord
    def witness_probe(self,x):
        assert 0<=x<self.n0
        return self.gate_probe(x)
    def eval(self,x):
        assert N.raw_verify(self.raw,x)
        sigma,ok=U.Q.evaluate(self.D,tuple(x)+(1,),0,U.mul2)
        assert ok
        return sigma

def reference_base(plan,sigma):
    # Actual prior ST and pad library; avoid huge outer frames.
    R=ST.compile_system(plan.D.eqs)
    w=R.witness(sigma,U.mul2)
    assert R.check_witness(w,U.mul2)
    shp,core,ax=P.eq_core(plan.a0,plan.c0)
    W0=P.pad(R.T,R.dim,P.unpack(w,R.dim),shp,core,ax)
    # Actual reference factor padding only for huge scalar count, no n^3.
    out=[tuple(v+(0,)*plan.s for v in term)for term in W0.terms]
    for i in range(plan.s):
        out.append((P.unit(plan.n,plan.c0+1+i),)*3)
    assert len(out)==plan.k
    return out

# Generic ordinary native record canonicalization: given ACTUAL valid
# elapsed and checked rows, deterministic rebuild not nominal exponent.
def canonical_native(E,Fm,u,challenge,rec):
    from dataclasses import replace
    assert Q.check_q(E,Fm,u,challenge,rec)
    F=Q.unmark(Fm);q,rows=Q.N.parse(E,5)
    M=Q.N.Machine(F,5,q,lambda s,a,w:rows[Q.N.scan_index(s,a,w)])
    R=[Q.snap(M)]
    for _ in range(rec.t):M.step();R.append(Q.snap(M))
    c=Q.build(E,F,R,rec.d,tuple(Q.unmark(rec.assignment))if rec.yes else ())
    assert Q.check_q(E,Fm,u,challenge,c)
    return c
