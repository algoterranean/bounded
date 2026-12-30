"""Mixed-place fiber divisibility on one parsimonious native raw CNF."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
sys.path.insert(0,str(C/"C2537_C2544/R2537"))
from native_prefix import check_er_native,encode_proof,parse_raw
def raw(F):return bytes(Q.mark(Q.N.encode_formula(F)))
def ext_bits(a,r,n2):
    return list(a[:r+n2])+[b for t in a[r+n2:] for b in (t%2,t//2)]
def poly(terms,a,p): 
    def mon(S):
        z=1
        for i in S:z*=a[i]
        return z
    return sum(c*mon(S) for c,S in terms)%p
def holds(E,a):return all(poly(t,a,p)==0 for p,t in E)
def budgets(E,r,n2,n3):
    domains=[set(range(r,r+n2)),set(range(r+n2,r+n2+n3))]
    B=[]
    for q,H in zip((2,3),domains):
        d=[]
        for p,t in E:
            if p==q:d.append(max([sum(i in H for i in S) for c,S in t if c%p]+[0]))
            else:d.append((q-1)*len({i for c,S in t if c%p for i in S if i in H}))
        B.append((sum(d),max([1]+d)))
    b,d=B[0]
    return max(0,(n2-b+d-1)//d),int(B[1][0]<n3)
class Compiler:
    def __init__(self,n):
        self.n=n;self.F=[];self.ops=[]
    def gate(self,args,fn):
        args=tuple(args);z=self.n;self.n+=1;self.ops.append((args,fn))
        # Repeat inputs allowed; inconsistent local rows become tautologies.
        for v in product((0,1),repeat=len(args)):
            self.F.append(list(dict.fromkeys([(i,1-b) for i,b in zip(args,v)]+[(z,int(fn(v)))])))
        return z
    def const(self,x):return self.gate((),lambda _:x)
    def and_(self,a,b):return self.gate((a,b),lambda v:v[0]&v[1])
    def xor(self,a,b):return self.gate((a,b),lambda v:v[0]^v[1])
    def arithmetic(self,a,b,p,kind):
        if p==2:return (self.and_(a[0],b[0]) if kind=="mul" else self.xor(a[0],b[0]),)
        def value(v):
            x=v[0]+2*v[1];y=v[2]+2*v[3]
            return (x*y if kind=="mul" else x+y)%3
        return (self.gate(a+b,lambda v:value(v)%2),self.gate(a+b,lambda v:value(v)//2))
    def number(self,c,p):return (self.const(c%2),) if p==2 else (self.const(c%3%2),self.const(c%3//2))
    def equation(self,p,t,args):
        vals=[(a[0],) if p==2 else a if len(a)==2 else (a[0],self.const(0)) for a in args]
        z=self.number(0,p)
        for c,S in t:
            a=self.number(c,p)
            for i in S:a=self.arithmetic(a,vals[i],p,"mul")
            z=self.arithmetic(z,a,p,"add")
        self.F.extend([[(v,0)] for v in z])
    def system(self,E,args,r,n2):
        for a in args[r+n2:]:self.F.append([(a[0],0),(a[1],0)])
        for p,t in E:self.equation(p,t,args)
    def extend(self,a):
        a=list(a)
        for args,fn in self.ops:a.append(int(fn(tuple(a[i] for i in args))))
        return a
    def finish(self):
        self.F.append([(self.n-1,0),(self.n-1,1)])
        return raw(self.F)
def args_for(r,n2,n3,off):
    return [(j,) for j in range(r)]+[(off+j,) for j in range(n2)]+[(off+n2+2*j,off+n2+2*j+1) for j in range(n3)]
def source(E,r,n2,n3):
    comp=Compiler(r+n2+2*n3);comp.system(E,args_for(r,n2,n3,r),r,n2);return comp,comp.finish()
def collision(E,r,n2,n3,s):
    w=n2+2*n3;comp=Compiler(r+(s+1)*w);first=0
    for k in range(s+1):
        comp.system(E,args_for(r,n2,n3,r+k*w),r,n2)
        if k==0:first=len(comp.F)
    for i,j in combinations(range(s+1),2):
        ds=[comp.xor(r+i*w+k,r+j*w+k) for k in range(w)];comp.F.append([(z,1) for z in ds])
    return comp,comp.finish(),first
def first_copy_er(F,ncl):
    db=parse_raw(F);seen={c:i for i,c in enumerate(db)};active=set(db[:ncl]);rec=[]
    while active:
        if frozenset() in active:return encode_proof(rec,seen[frozenset()])
        V=set(abs(i) for cl in active for i in cl)
        if not V:break
        p=min(V,key=lambda v:(sum(v in c for c in active)*sum(-v in c for c in active),v))
        pos=[c for c in active if p in c and -p not in c];neg=[c for c in active if -p in c and p not in c]
        nxt={c for c in active if p not in c and -p not in c}
        for a in sorted(pos,key=lambda c:tuple(sorted(c))):
            for b in sorted(neg,key=lambda c:tuple(sorted(c))):
                z=(a-{p})|(b-{-p})
                if any(-x in z for x in z):continue
                if z not in seen:
                    seen[z]=len(db)+len(rec);rec.append(('s',seen[a],seen[b],p,sorted(z)))
                if not z:return encode_proof(rec,seen[z])
                nxt.add(z)
        active=nxt
    return None
def verify(F,E,r,n2,n3,s,G,proof):
    if min(n2,n3)<1 or r<0 or s<1 or s>len(G) or r+n2+2*n3>len(F):return False
    if any(p not in (2,3) or any(i<0 or i>=r+n2+n3 for c,S in t for i in S) for p,t in E):return False
    k,j=budgets(E,r,n2,n3)
    if k==0 or j==0 or s>=2**k*3**j:return False
    return source(E,r,n2,n3)[1]==F and collision(E,r,n2,n3,s)[1]==G and check_er_native(G,proof)

def linear(p,vs,c=0):return (p,[(1,(v,)) for v in vs]+[(c,())])
def test(E,r,n2,n3):
    c,F=source(E,r,n2,n3);k,j=budgets(E,r,n2,n3);P=2**k;Q3=3**j
    xs=list(product((0,1),repeat=n2));zs=list(product(range(3),repeat=n3))
    counts=[];checks=0
    for y in product((0,1),repeat=r):
        M=[[int(holds(E,y+x+z)) for z in zs] for x in xs]
        for ix,x in enumerate(xs):
            for iz,z in enumerate(zs):
                a=y+x+z; got=bool(Q.val(F,Q.mark(c.extend(ext_bits(a,r,n2)))))
                assert got==bool(M[ix][iz]);checks+=1
        assert all(sum(M[ix][iz] for ix in range(len(xs)))%P==0 for iz in range(len(zs)))
        assert all(sum(m)%Q3==0 for m in M)
        cnt=sum(map(sum,M));assert cnt%(P*Q3)==0;counts.append(cnt)
    return c,F,k,j,counts,checks
def main():
    # Both fields contribute, all hidden variables occur, sharp positive count = 6.
    pos=[linear(2,[0,1]),linear(3,[2,3])]
    _,F,k,j,count,c1=test(pos,0,2,2);assert (k,j,count)==(1,1,[6])
    cc,CG,_=collision(pos,0,2,2,5)
    sol=[a+b for a in product((0,1),repeat=2) for b in product(range(3),repeat=2) if holds(pos,a+b)]
    low=[q for a in sol for q in ext_bits(a,0,2)]
    assert len(sol)==6 and Q.val(CG,Q.mark(cc.extend(low)))
    # Cross-coupled genuinely mixed source: no unused hidden coordinates.
    coupled=[linear(2,[0,1,2,3,4]),linear(3,[4,5,6,7,0])]
    _,_,kc,jc,ct,c2=test(coupled,0,4,4);assert (kc,jc,ct)==(2,1,[216])
    # Negative fixture: product 6 > ambiguity cap 5, individual tests cannot conclude.
    neg=[linear(2,[0,1,2]),linear(2,[0,1,2],1),linear(3,[3,4])]
    _,F,k,j,count,c3=test(neg,0,3,2);assert (k,j,count)==(1,1,[0])
    cc,G,first=collision(neg,0,3,2,5);proof=first_copy_er(G,first)
    assert proof is not None and verify(F,neg,0,3,2,5,G,proof)
    assert not verify(F,neg,0,3,2,6,G,proof)
    assert not verify(F,neg,0,3,2,5,bytes(G[:-1])+b'\x00',proof)
    assert not verify(F,neg,0,3,2,5,G,proof[:-1]+b'\x00')
    print("native parsimonious extension checks",c1+c2+c3)
    print("sharp count",6,"actual 6-copy collision witness verified; coupled count",216,"divisor",12)
    print("actual mixed sparse ER receipt",len(F),"source bits",len(G),"collision bits",len(proof),"ER proof bits")
    print("three tampered receipts rejected; both individual divisors <= 5, product divisor 6")
if __name__=="__main__":main()
