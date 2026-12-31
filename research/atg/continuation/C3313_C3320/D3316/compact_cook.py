"""Actual explicit native CNF of arbitrary-width compact-factor witness plus
inductive span certificate. All guessed bonds padded to actual paid cap."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3305_C3312/D3308'))
from span_transport import diff,make,verify
from projectseq import *
sys.path.insert(0,str(R/'C3217_C3224/D3218'))
from rank_sat import CNF,N

def bits(n,w):return tuple((n>>i)&1 for i in range(w))
def val(b):return sum(x<<i for i,x in enumerate(b))
def pad(z,k,d,j,h):
    assert goodtrain(z,k,d,j,h)
    ls=[{key:tuple(row)+(0,)*(h-len(row))for key,row in layer.items()}for layer in z.layers]
    return Train((h,)*(j+1),z.initial,z.final,ls)

class Cook:
    def __init__(self,T,d,k,j,h):
        if len(T)!=d[0]*d[1]*d[2] or min(*d,k,j,h)<1:raise ValueError
        self.T,self.d,self.k,self.j,self.h=T,d,k,j,h
        self.r=h**3+1; r=self.r
        self.letters=tuple(product(*map(range,d)))
        # Primary bit order fixed by paid dimensions; no variable widths
        # or nominal k^j fields.
        v=0
        def fresh(n):
            nonlocal v
            a=tuple(range(v,v+n));v+=n;return a
        self.parts=[]
        for dim in d:
            u,f=fresh(h),fresh(h)
            ls=[{(t,x):tuple(fresh(h)for _ in range(h))
                 for t in range(k)for x in range(dim)}for _ in range(j)]
            self.parts.append((u,f,ls))
        self.rows=[tuple(fresh(r)for _ in range(r))for _ in range(j+1)]
        self.ic=fresh(r)
        self.cs=[{l:tuple(fresh(r)for _ in range(r))for l in self.letters}for _ in range(j)]
        self.nb=v;C=self.C=CNF(v)
        def prod3(a,b,c):return C.AND(C.AND(a,b),c)
        triples=tuple(product(range(h),repeat=3))
        def kron(us):return tuple(prod3(*(u[i]for u,i in zip(us,p)))for p in triples)
        init=kron([x[0]for x in self.parts])+(C.one,)
        fin=kron([x[1]for x in self.parts])+(C.one,)
        def dotv(a,b):return C.sx(C.AND(x,y)for x,y in zip(a,b))
        def lin(co,B):return tuple(dotv(co,[row[z]for row in B])for z in range(r))
        def eq(a,b):
            C.clauses.extend([[(a,False),(b,True)],[(a,True),(b,False)]])
        for a,b in zip(init,lin(self.ic,self.rows[0])):eq(a,b)
        for i in range(j):
            for x,y,z in self.letters:
                l=(x,y,z)
                mats=[q[2][i]for q in self.parts]
                D=[]
                for p in triples:
                    row=[]
                    for q in triples:
                        row.append(C.sx(prod3(mats[0][t,x][p[0]][q[0]],
                                               mats[1][t,y][p[1]][q[1]],
                                               mats[2][t,z][p[2]][q[2]])
                                        for t in range(k)))
                    D.append(tuple(row)+(C.zero,))
                D.append((C.zero,)*(r-1)+(C.one if T[(x*d[1]+y)*d[2]+z] else C.zero,))
                for b,co in zip(self.rows[i],self.cs[i][l]):
                    for a,c in zip([dotv(b,[row[z]for row in D])for z in range(r)],
                                   lin(co,self.rows[i+1])):eq(a,c)
        for b in self.rows[-1]:eq(dotv(b,fin),C.zero)
        C.clauses.extend([[(i,True),(i,False)]for i in range(C.next)])
    def raw(self):return N.encode_formula(self.C.clauses)
    def assignment(self,tr,rawcheck=True):
        T,d,k,j,h,r=self.T,self.d,self.k,self.j,self.h,self.r
        pp=[pad(z,k,n,j,h)for z,n in zip(tr,d)]
        A0=diff(T,d,k,pp);cert=make(A0)
        assert verify(A0,cert)
        rows,ic,cs=cert;a=[0]*self.nb
        def setbits(ids,b):
            assert len(ids)==len(b)
            for i,z in zip(ids,b):a[i]=z
        for z,(u,f,ls) in zip(pp,self.parts):
            setbits(u,bits(z.initial,h));setbits(f,bits(z.final,h))
            for old,new in zip(z.layers,ls):
                for key,ids in new.items():
                    for v,rr in zip(old[key],ids):setbits(rr,bits(v,h))
        for i,B in enumerate(rows):
            for q,R0 in zip(B+[0]*(r-len(B)),self.rows[i]):setbits(R0,bits(q,r))
        setbits(self.ic,bits(ic,r))
        for i,C0 in enumerate(cs):
            for l,v in self.cs[i].items():
                co=C0.get(l,())
                for p,ids in zip(tuple(co)+(0,)*(r-len(co)),v):setbits(ids,bits(p,r))
        out=self.C.eval(a)
        if rawcheck: assert N.raw_verify(self.raw(),out)
        return out
    def trains(self,a):
        h,j=self.h,self.j;out=[]
        def read(ids):return val([a[i]for i in ids])
        for u,f,ls in self.parts:
            new=[{key:tuple(read(rr)for rr in rows)for key,rows in layer.items()}for layer in ls]
            out.append(Train((h,)*(j+1),read(u),read(f),new))
        return out

def wide_to_sat(F):
    inp=compact_parse(F,True)
    if inp is None:return W.mark(N.encode_formula([[]]))
    T,d,k,j=inp
    return W.mark(Cook(T,d,k,j,len(F)).raw())

def wide_to_sat_lift(F,w):
    if not compact_verify(F,w,True):return ()
    T,d,k,j=compact_parse(F,True)
    tr=[parse_train(u,k,n,j,len(F))for u,n in zip(W.parseframes(W.unmark(w),3),d)]
    return W.mark(Cook(T,d,k,j,len(F)).assignment(tr))

def wide_to_sat_project(F,rawVal):
    inp=compact_parse(F,True);a=W.unmark(rawVal)
    if inp is None or a is None:return ()
    T,d,k,j=inp;C=Cook(T,d,k,j,len(F))
    if not N.raw_verify(C.raw(),a):return ()
    tr=C.trains(a)
    w=compact_witness(tr,d,k,j)
    assert compact_verify(F,w,True)
    return w

if __name__=='__main__':
    for h,j in ((1,2),(2,1)):
        T=(1,);d=(1,1,1);k=1
        tr=[scalar_train([((1,),(1,),(1,))],axis,j)for axis in range(3)]
        C=Cook(T,d,k,j,h);w=C.assignment(tr,rawcheck=h==1)
        rr=C.trains(w)
        assert full_mismatch(T,d,k,j,rr) is None
        a=list(w[:C.nb]);a[C.ic[0]]^=1
        bad=C.C.eval(a)
        if h==1:
            raw=C.raw()
            assert N.raw_verify(raw,w) and not N.raw_verify(raw,bad)
            print('typed compact Cook width/layers',h,j,'primary',C.nb,'total',C.C.next,'raw bits',len(raw),'actual Val roundtrip and corrupt coefficient reject',1,1,flush=True)
        else:
            # Explicit checked Boolean clauses, no physical unary raw stream.
            def check(w):
                return all(any(bool(w[i])==b for i,b in c)for c in C.C.clauses)
            assert check(w) and not check(bad)
            print('typed width2 Cook explicit clause checks (raw stream unallocated)',len(C.C.clauses),'primary',C.nb,'total',C.C.next,'valid and tampered',1,1,flush=True)
    # Malformed descriptor totalization never allocates a guessed huge table.
    for F in ((),(0,),W.mark(()),W.mark(W.frame([W.mark(()),(1,)]))):
        raw=W.unmark(wide_to_sat(F))
        assert raw==N.encode_formula([[]]) and not N.raw_verify(raw,())
    print('malformed descriptor to actual fixed contradiction',4)
    from canon import Plan
    plan_checks=0
    for n in (1,2,4,8,16):
        # A legal increasing-variable source and a separate count-growth source.
        for clauses in ([[(n-1,True)]], [[(0,True)]]*n):
            raw=N.encode_formula(clauses);p=Plan(raw,1,1);q=Plan(raw,p.q,1)
            assert q.j==q.c0-1 and q.s>=A.safe_scalar(q.k0,q.delta,q.j)
            assert q.k-q.n==q.delta
            assert q.q>=n
            assert len(raw)<= 6*(q.q+1)**2
            plan_checks+=1
    print('symbolic actual growing source plans, no powered or huge base allocation',plan_checks)
