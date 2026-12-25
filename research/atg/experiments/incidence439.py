"""G439 controlled actual raw verifier/physical trace combined tensor."""
import sys,itertools,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,V
from repeat414 import shorttrace,records,pump
# Same genuine finite delay/emission/work-head ramp design as G431 Cartesian control.
partials=['','0','1','00','01','10','11']
canonical=('',True,0,False)
normal=[canonical]+[(p,f,k,r) for p in partials for f in (False,True) for k in range(4)
                    for r in (False,True) if (p,f,k,r)!=canonical]
states=normal+list(range(1,25));idx={s:i for i,s in enumerate(states)};q=len(states)
def rule(s,i,a,b):
    st=states[s]
    if i==0:return 0,a,b,2,1,1,0
    if i==3:return q+1,a,b,1,1,1,0
    if isinstance(st,int):
        return (idx[st-1],a,b,1,1,1,0) if st>1 else (idx['',False,0,False],a,b,2,1,1,0)
    p,first,k,ramp=st;p+=str(i-1);dj=2 if ramp else 1;em=0
    if len(p)==3:
        tok=int(p,2);p=''
        if tok in (0,1):first=True;k=0;ramp=False
        elif tok in (2,3):
            if first and tok==3:return idx[24],a,b,1,1,1,0
            first=False;k=0
        elif tok==4:
            if k==1:em=1
            k=min(3,k+1);ramp=ramp or k==3
        elif tok==5:k=0
    return idx[p,first,k,ramp],a,b,2,dj,1,em
e=table(q,rule)
A=cnf([[1,-1]]);B=cnf([[-1,1]]);C=cnf([[2,-2]]);Marker=cnf([[200]]);D=A
t=4
witnesses=[]
for i in range(t):
    bits=[0]*200;bits[-1]=1
    if i:bits[i-1]=1
    witnesses.append(''.join(map(str,bits)))
F=[]
for w in witnesses:
    pins=cnf([[(k+1) if w[k]=='1' else -(k+1)] for k in range(t-1)])
    F.append(A+B+C+Marker+D+pins)
matrix=[[int(V(f,w)) for w in witnesses] for f in F]
assert all(matrix[i][j]==(i==j) for i in range(t) for j in range(t))
def rank(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in basis:basis[j]=x;break
            x^=basis[j]
    return len(basis)
def bitsrow(v):return sum(x<<j for j,x in enumerate(v))
assert rank(map(bitsrow,matrix))==t
jets=[[r[0]]+[r[j]^r[0] for j in range(1,t)] for r in matrix]
assert rank(map(bitsrow,jets))==t
# True full earlier affine hull rejection, not merely distinct points.
flags=0
for i in range(1,t):
    for z in itertools.product((0,1),repeat=i-1):
        w=list(witnesses[0])
        for k,b in enumerate(z):
            if b:w[k]='1'
        assert not V(F[i],''.join(w));flags+=1

g=[len(A),len(B),len(C),len(D)];lefts=[0,len(A),len(A+B),len(A+B+C+Marker)]
VEC=[(-2,1,0,1),(1,0,0,-1),(-5,0,4,0)]
size=3;r0=(7*(size-1)+1,1,1,size)
grid=list(itertools.product(range(size),repeat=3))
def alloc(I):return tuple(r0[k]+sum(i*v[k] for i,v in zip(I,VEC)) for k in range(4))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def shift(I):return [x-1 for x in alloc(I)]
allrows=[];words=set();target=None;allh=None;common=None;compared=0
for i,f in enumerate(F):
    z=shorttrace(e,f);cuts=records(z);Te=[];Ee=[]
    for l,gg in zip(lefts,g):
        r=l+gg
        assert len(cuts[l])==len(cuts[r])==1 and [x for _,x in cuts[l]]==[x for _,x in cuts[r]]
        hs=[h for h in range(len(z)-1) if l<z[h][1]<=r]
        Te.append(len(hs));Ee.append(sum(len(z[h+1][-1])-len(z[h][-1]) for h in hs))
    assert Te[:3]==[24,48,30] and Ee[:3]==[0,0,2]
    ml=len(A+B+C);mr=ml+len(Marker)
    ramp=[h for h in range(len(z)-1) if ml<z[h][1]<=mr and ml<z[h+1][1]<=mr
          and z[h+1][2]==z[h][2]+1 and z[h+1][1]==z[h][1]+1 and len(z[h+1][-1])==len(z[h][-1])]
    assert ramp==list(range(min(ramp),max(ramp)+1));b=min(ramp);L=len(ramp)
    H=g[:3]+[0];P=Te[:3]+[0];O=Ee[:3]+[0]
    h=b+max(dot(P,shift(I)) for I in grid)+5
    if allh is None:allh=h
    assert h==allh
    tuples=set()
    for I in grid:
        r=alloc(I);assert min(r)>0
        G,zz=f,z;pos=0
        for blk,k in zip((A,B,C),r[:3]):
            G,zz,_=pump(zz,G,pos,pos+len(blk),k);pos+=len(blk)*k
        pos+=len(Marker);G,zz,_=pump(zz,G,pos,pos+len(D),r[3])
        assert zz==shorttrace(e,G);compared+=len(zz)
        assert zz[-1][0]==q+1 and h<=(len(G)+2)**2
        if target is None:target=len(G)
        assert len(G)==target
        actualrow=[int(V(G,w)) for w in witnesses];assert actualrow==matrix[i]
        u=h-b-dot(P,shift(I));assert 0<=u<=L;old=z[b+u]
        got=(zz[h][1],len(zz[h][-1]),zz[h][2])
        assert got==(old[1]+dot(H,shift(I)),len(old[-1])+dot(O,shift(I)),old[2])
        tuples.add(got);words.add(G);allrows.append((i,got,actualrow))
    assert len(tuples)==size**3
    if common is None:common=tuples
    assert tuples==common
assert len(words)==len(allrows)==t*size**3
labels={lam:j for j,lam in enumerate(sorted(common))}
tensor=[bitsrow(row)<<(t*labels[lam]) for i,lam,row in allrows]
assert rank(tensor)==len(allrows)
# Actual sample and proposed rho=1 feature rank: multiplicity and nested slice lower bound.
rho=1;mu=(t+rho-1)//rho
ceilhalf=lambda s:(s+1)//2
bound=ceilhalf(size*ceilhalf(size*ceilhalf(size*mu)))
print(f"passed {t} actual basis pin rows, {flags} full prior-affine checks, native degree-one jet rank {t}; {len(words)} actual canonical words, common tuple rank {len(common)}, joint tensor rank {rank(tensor)}, {compared} reconstructed/real rows; rho=1 multiplicity bound {bound}")
# Additional arbitrary overlap triangular matrices check exact block-rank addition.
rng=random.Random(439)
for _ in range(200):
    n=6;M=[[int(i==j) if j<=i else rng.randrange(2) for j in range(n)] for i in range(n)]
    pairs=[(i,l) for i in range(n) for l in rng.sample(range(8),rng.randrange(1,9))]
    mat=[bitsrow(M[i])<<(n*l) for i,l in pairs]
    assert rank(mat)==len(pairs)
print("passed 200 additional overlapping actual-matrix-shaped triangular block rank controls")
