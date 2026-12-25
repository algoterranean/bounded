"""Authentic entry-path domains, exact coverage, and actual bad subflat."""
import piece568 as f
from itertools import product,combinations
from functools import reduce
from operator import xor
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
def Gof(x):
    left=f.A+cnf([[(j+3)*(1 if x[j] else -1)] for j in range(3)])
    right=f.B+cnf([[-6,3],[-6,4],[-6,5],[6,-3,-4,-5]])
    return left+f.pad(f.L-len(left))+right+f.pad(f.R-len(right))+f.pad(f.N-f.L-f.R)
# Lift by 50 independent pristine/dormant binary trit fields on old A
# coordinates beyond actual source support. No visited work coordinate is
# changed. Explicit finite control support includes these fields and B origin.
W=54;N=f.N
def lift(X):
    ans=sum(1<<(3*i) for i in range(2*W))
    for p in range(f.W):
        ans=f.write(ans,p,f.trit(X,p));ans=f.write(ans,W+p,f.trit(X,f.W+p))
    return ans
dormant=tuple((1<<(3*i))|(1<<(3*i+1)) for i in range(4,W))
base=lift(f.bad);orig=f.basis(lift(x)^base for x in f.good)
Master=base,f.basis((*orig,*dormant))
assert len(Master[1])==53
def fiber(A,linear,offset,target):
    # Solve linear(x)^offset=target carrying full-vector kernel basis.
    a,B=A;D={};K=[]
    for b in B:
        u=linear(b);v=b
        while u:
            k=u.bit_length()-1
            if k in D:u^=D[k][0];v^=D[k][1]
            else:D[k]=(u,v);break
        if u==0:K.append(v)
    u=linear(a)^offset^target;v=a
    while u:
        k=u.bit_length()-1
        if k not in D:return None
        u^=D[k][0];v^=D[k][1]
    return v,f.basis(K)
def intersect(A,B):
    return fiber(A,lambda x:f.rem(B[1],x),0,f.rem(B[1],B[0]))
def build_path(x):
    G=Gof(x);raw=[0]+[int(v)+1 for v in G]+[3]
    s,i,j,k,t,small=f.actual[x][0];t0=t;real=lift(small)
    D=Master;mask=const=0;S='';pairs=[]
    while s<f.q and t<f.H:
        aa,bb=f.trit(real,j),f.trit(real,W+k)
        pair=(1<<aa)|(1<<(3+bb));pairs.append(pair)
        P=lambda X:((X>>(3*j))&7)|(((X>>(3*(W+k)))&7)<<3)
        D=fiber(D,lambda X:P(X&~mask),P(const),pair);assert D is not None
        d,a,b,di,dj,dk,o=f.rs[((s*4+raw[i])*3+aa)*3+bb]
        for p,v in ((j,a),(W+k,b)):
            field=7<<(3*p);mask|=field;const=(const&~field)|(1<<(3*p+v))
            real=f.write(real,p,v)
        s,i,j,k,t=d,min(N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),t+1
        if o:S+=str(o-1)
    desc=(t-t0,S,s==f.q)
    assert desc==f.actual[x][1] and len(D[1])==50
    assert f.member(D,lift(small))
    assert (lift(small)&~mask)|const==real
    return D,desc,(mask,const),tuple(pairs)
leaves={x:build_path(x) for x in product((0,1),repeat=3)}
for (a,A),(b,B) in combinations(leaves.items(),2):
    assert A[3]!=B[3] and intersect(A[0],B[0]) is None
def restrict(C,L):
    count=0;descs=set()
    for D,desc,_,_ in L:
        I=intersect(C,D)
        if I is not None:
            count+=1<<len(I[1]);descs.add(desc)
    if count!=1<<len(C[1]):return 'uncovered',count
    if len(descs)!=1:return 'conflict',count
    return 'certified',count
assert restrict(Master,list(leaves.values()))[0]=='conflict'
# Actual good restriction first tag0 (four genuine path domains lifted).
goodtag=[x for x in leaves if x[0]==0]
a=lift(f.actual[goodtag[0]][0][-1]);C=a,f.basis([lift(f.actual[x][0][-1])^a for x in goodtag]+list(dormant))
assert len(C[1])==52
partial=[leaves[x] for x in leaves if x!=goodtag[0]]
assert restrict(C,partial)==('uncovered',3*(1<<50))
assert restrict(C,list(leaves.values()))==('certified',1<<52)
# Exact difference C\one path domain: first nonzero quotient constraints.
def difference(C,I):
    assert f.member(C,I[0]) and all(f.rem(C[1],b)==0 for b in I[1])
    Q=f.basis(f.rem(I[1],b) for b in C[1]);out=[]
    for j,v in enumerate(Q):out.append((I[0]^v,f.basis((*I[1],*Q[j+1:]))))
    return out
pieces=difference(C,leaves[goodtag[0]][0]);assert len(pieces)==2
assert sum(1<<len(B) for _,B in pieces)==3*(1<<50)
for A,B in combinations(pieces,2):assert intersect(A,B) is None
# Variant real source: true right-wall tail delay iff last two tag bits
# are one; first bit is free in a complete actual bad affine line.
def variant(s,i,a,b):
    st=f.states[s]
    if st[0]=='tail' and st[1]==0:
        return (f.ids[('delay',)] if st[2] else f.q),a,b,1,1,1,0
    return f.row(s,i,a,b)
q,rs=read_table(table(f.q,variant))
def variant_run(x):
    G=Gof(x);raw=[0]+[int(v)+1 for v in G]+[3]
    s=i=j=k=t=0;X=f.blank();out='';start=None;S=''
    while s<q and t<f.H:
        if i==f.L+f.R+1 and start is None:start=(s,i,j,k,t,X)
        d,a,b,di,dj,dk,o=rs[((s*4+raw[i])*3+f.trit(X,j))*3+f.trit(X,f.W+k)]
        X=f.write(f.write(X,j,a),f.W+k,b)
        s,i,j,k,t=d,min(N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),t+1
        if o:
            out+=str(o-1)
            if start:S+=str(o-1)
    assert s==q and V(G,out) and start is not None
    return start,(t-start[4],S,True)
actual={x:variant_run(x) for x in leaves}
assert len({st[:-1] for st,desc in actual.values()})==1
bad={st[-1] for x,(st,desc) in actual.items() if x[1:]==(1,1)}
good={st[-1] for x,(st,desc) in actual.items() if x[1:]!=(1,1)}
bad_desc={desc for x,(st,desc) in actual.items() if x[1:]==(1,1)}
good_desc={desc for x,(st,desc) in actual.items() if x[1:]!=(1,1)}
assert len(bad)==2 and len(good)==6 and len(bad_desc)==len(good_desc)==1 and bad_desc!=good_desc
z=next(iter(bad));Z=z,f.basis(x^z for x in bad)
H=z,f.basis(x^z for x in bad|good)
assert len(Z[1])==1 and len(H[1])==3
assert len({f.rem(Z[1],x^z) for x in good})==3
safe=difference(H,Z);assert len(safe)==2
assert all(intersect(D,Z) is None for D in safe)
assert all(any(f.member(D,x) for D in safe) for x in good)
print('entry-path atlas: 8 genuine width1200 histories rank53/codim3 leaves, disjoint exact coverage and missing acquisition; actual bad-line variant 2 bad/6 good same-key profiles, sharp two-piece quotient complement')
