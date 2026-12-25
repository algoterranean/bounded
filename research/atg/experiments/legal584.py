"""Rank-counted legal gaps and genuine local source-domain completion."""
import paths576 as p
import piece568 as f
from itertools import product
from functools import reduce
from operator import xor

def deficit(C,domains):
    total=0
    for D in domains:
        I=p.intersect(C,D)
        if I is not None:total+=1<<len(I[1])
    gap=(1<<len(C[1]))-total
    assert gap>=0
    return gap

def find_gap(C,domains):
    if not deficit(C,domains):return None
    a,B=C
    while B:
        U=(a,B[1:]);V=(a^B[0],B[1:])
        du,dv=deficit(U,domains),deficit(V,domains)
        assert du+dv==deficit((a,B),domains)
        a,B=U if du else V
        assert deficit((a,B),domains)>0
    assert not any(f.member(D,a) for D in domains)
    return a

def project_field(X,j):return (X>>(3*j))&7
def projection_values(C,j):
    a,B=C;P=f.basis(project_field(v,j) for v in B)
    return {project_field(a,j)^u for u in f.combinations_xor(P)}
def partition(C):
    legal={1,2,4}
    bad=[j for j in range(2*p.W) if not projection_values(C,j)<=legal]
    parts=[C]
    for j in bad:
        new=[]
        for D in parts:
            for v in legal:
                I=p.fiber(D,lambda x:project_field(x,j),0,v)
                if I is not None:new.append(I)
        parts=new
    assert all(all(projection_values(A,j)<=legal for j in range(2*p.W)) for A in parts)
    return parts,bad
# Common actual tail entry context and known literal tail for all actual targets.
s0,i0,j0,k0,t0,_=f.actual[(0,0,0)][0];known=p.Gof((0,0,0))
raw=[0]+[int(b)+1 for b in known]+[3]
def local_leaf(M,X):
    assert f.member(M,X)
    assert all(project_field(X,j) in (1,2,4) for j in range(2*p.W))
    s,i,j,k,t=s0,i0,j0,k0,t0;real=X;D=M;mask=const=0;out='';pairs=[]
    while s<f.q and t<f.H:
        assert i>=i0 # never scan any unavailable raw symbol
        aa,bb=f.trit(real,j),f.trit(real,p.W+k)
        pair=(1<<aa)|(1<<(3+bb));pairs.append(pair)
        P=lambda X:project_field(X,j)|(project_field(X,p.W+k)<<3)
        D=p.fiber(D,lambda v:P(v&~mask),P(const),pair);assert D is not None
        d,a,b,di,dj,dk,o=f.rs[((s*4+raw[i])*3+aa)*3+bb]
        for pos,v in ((j,a),(p.W+k,b)):
            field=7<<(3*pos);mask|=field;const=(const&~field)|(1<<(3*pos+v));real=f.write(real,pos,v)
        s,i,j,k,t=d,min(f.N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),t+1
        if o:out+=str(o-1)
    assert s==f.q and f.member(D,X) and ((X&~mask)|const)==real
    return D,(t-t0,out,True),(mask,const),tuple(pairs)

def complete(M):
    parts,bad=partition(M);leaves=[];witness=[]
    while True:
        Dlist=[L[0] for L in leaves]
        X=next((x for C in parts if (x:=find_gap(C,Dlist)) is not None),None)
        if X is None:break
        L=local_leaf(M,X)
        assert all(p.intersect(L[0],old[0]) is None for old in leaves)
        leaves.append(L);witness.append(X)
        assert len(leaves)<=16
    assert all(deficit(C,[L[0] for L in leaves])==0 for C in parts)
    return leaves,parts,bad,witness
L0,C0,B0,W0=complete(p.Master)
assert len(L0)==8 and len(C0)==1 and not B0
assert all(len(p.Master[1])-len(L[0][1])==3 for L in L0)
assert {L[1] for L in L0}=={desc for _,desc in f.actual.values()}
# Expand one actually read field from 0/1 to all three trits + illegal 111.
M=(p.Master[0],f.basis((*p.Master[1],(1<<0)|(1<<2))))
assert len(M[1])==54
L1,C1,B1,W1=complete(M)
assert B1==[0] and len(C1)==3 and len(L1)==12
assert all(len(M[1])-len(L[0][1])==4 for L in L1)
assert deficit(M,[L[0] for L in L1])==4*(1<<50)
assert any(project_field(x,0)==4 for x in W1) # actual legal local paths not observed global histories
assert all(project_field(x,0)!=7 for x in W1)
assert len({L[1] for L in L1})==2
# Concrete actual full-history singleton boundary at first raw B cell.
samples={}
for x in product((0,1),repeat=3):
    G=p.Gof(x);rawG=[0]+[int(b)+1 for b in G]+[3];s=i=j=k=t=0;X=f.blank()
    while i!=f.L+1:
        d,a,b,di,dj,dk,o=f.rs[((s*4+rawG[i])*3+f.trit(X,j))*3+f.trit(X,f.W+k)]
        X=f.write(f.write(X,j,a),f.W+k,b)
        s,i,j,k,t=d,min(f.N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),t+1
        assert s<f.q
    start=(s,i,j,k,t,rawG[i])
    d,a,b,di,dj,dk,o=f.rs[((s*4+rawG[i])*3+f.trit(X,j))*3+f.trit(X,f.W+k)]
    Y=f.write(f.write(X,j,a),f.W+k,b)
    assert d<f.q and di==2 and X==Y and o==0
    samples[x]=(start,X,Y)
assert len({v[0] for v in samples.values()})==1
z=samples[(1,1,1)][1]
H=z,f.basis(X^z for _,X,Y in samples.values())
R=p.difference(H,(z,()))
# Here exact local row endpoint map is identity on the entire legal chart:
# the old input row preserves the two written fields for each scanned pair.
s,i,j,k,t,sym=next(iter(samples.values()))[0]
for a,b in product(range(3),repeat=2):
    d,aa,bb,di,dj,dk,o=f.rs[((s*4+sym)*3+a)*3+b]
    assert aa==a and bb==b and di==2 and o==0
preimages=[p.intersect(H,A) for A in R]
witness=find_gap(H,preimages)
assert witness==z and samples[(1,1,1)][2]==witness
print('legal gap completion: rank53/8 paths; rank54 one illegal field/3 legal fibers/12 local paths, exact legal cover despite binary deficit; actual singleton boundary witness matched genuine target 111')
