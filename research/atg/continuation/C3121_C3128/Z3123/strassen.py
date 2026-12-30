"""Actual nonlinear Strassen commutator minors in original ROOT3063 F2 IPS.
Imported previous cycle controls print separately."""
from pathlib import Path
import itertools as it,random,sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3113_C3120/Z3115'))
import koszul as K
F=K.F;R=K.R;P=K.P;DAG=K.DAG
rng=random.Random(3123)
# Original nested ConePack layout: concatenate each unary-length/data prefix,
# append center marker and one close bit per item. Cursor decoder avoids copying
# the complete remaining suffix at every step. Gate parser unchanged.
oldenc,olddec=P.enc,P.dec
def fastenc(ws):
    out=[]
    for w in ws:out.extend([1]*len(w));out.append(0);out.extend(w)
    out.extend([1]*(len(ws)+1));return tuple(out)
def fastdec(w):
    p=0;e=len(w);out=[]
    while not(e==p+1 and w[p]==1):
        if e<=p or w[e-1]!=1:return None
        e-=1
        try:q=w.index(0,p,e)
        except ValueError:return None
        l=q-p;p=q+1
        if p+l>e:return None
        out.append(w[p:p+l]);p+=l
    return out
for _ in range(100):
    ws=[tuple(rng.randrange(2) for _ in range(rng.randrange(20))) for _ in range(rng.randrange(12))]
    q=oldenc(ws);assert fastenc(ws)==q and fastdec(q)==olddec(q)
    for _ in range(10):
        w=tuple(rng.randrange(2) for _ in range(rng.randrange(80)))
        assert fastdec(w)==olddec(w)
P.enc=fastenc;P.dec=fastdec
def mm(A,B,add,mul,z):
    return [[fold((mul(a,b) for a,b in zip(row,col)),add,z) for col in zip(*B)] for row in A]
def fold(L,add,z):
    for x in L:z=add(z,x)
    return z
def madd(A,B,add):
    return [[add(a,b) for a,b in zip(r,s)] for r,s in zip(A,B)]
def adj(A,det):
    n=len(A)
    return [[det([[A[i][j] for j in range(n) if j!=h] for i in range(n) if i!=k])
             for k in range(n)] for h in range(n)]
def comm(A,B,C,add,mul,z,det):
    J=adj(A,det)
    return madd(mm(mm(B,J,add,mul,z),C,add,mul,z),mm(mm(C,J,add,mul,z),B,add,mul,z),add)
def fcomm(A,B,C,f):
    return comm(A,B,C,lambda a,b:a^b,lambda a,b:P.mul(a,b,f),0,lambda J:F.Z.detval(J,f))
def slices(T,d,ax,indices):
    oth=[i for i in range(3) if i!=ax];assert d[oth[0]]==d[oth[1]]
    def id(t,i,j):
        r=[None]*3;r[ax]=t;r[oth[0]]=i;r[oth[1]]=j
        return (r[0]*d[1]+r[1])*d[2]+r[2]
    n=d[oth[0]]
    return [[[id(t,i,j) for j in range(n)]for i in range(n)]for t in indices]
def values(T,L):return [[[T[i]for i in row]for row in S] for S in L]
def cert(T,d,k,ax,inds):
    n=d[[i for i in range(3)if i!=ax][0]]
    if len(set(inds))<3 or k<n or 2*(k-n)>=n:return None
    s=2*(k-n)+1
    L=slices(T,d,ax,inds);A,B,C=values(T,L)
    if F.Z.detval(A,0b11)!=1:return None
    H=fcomm(A,B,C,0b11);ij=F.minor(H,s-1)
    if ij is None:return None
    I,J=ij;M=[[H[i][j]for j in J]for i in I]
    assert F.Z.detval(M,0b11)==1
    v,mon=R.dims_eq(d,k);D=DAG(v+len(mon)+v);X=D.X
    base=[D.sum(D.mul(D.mul(X[a],X[b]),X[c]) for a,b,c in ts)for ts in mon]
    plus=[D.add(h,X[v+i]) for i,h in enumerate(base)]
    def hh(W):
        a,b,c=values(W,L)
        H=comm(a,b,c,D.add,D.mul,D.z,D.det)
        return D.det([[H[i][j]for j in J]for i in I])
    zz=D.add(hh(plus),hh(base));assert zz==len(D.G)-1
    G=D.G;deg=R.syn_degree(G);assert deg<=3*(n+1)*s
    db=max(1,3*deg);m=max(4,(db+1).bit_length()+3)
    f=next((1<<m)|j for j in range(1,1<<m,2) if P.irr((1<<m)|j,m))
    assert (1<<m)>8*db
    raw=P.code(G);assert P.parser(raw,v+len(mon)+v)==G
    pkt=P.enc([raw,P.bits(f,m+1)]);assert P.dec(pkt)==[raw,P.bits(f,m+1)]
    return v,mon,G,pkt,m,f,H,I,J
def bitsrows(L):return [[int(a)for a in row]for row in L]
n=5;d=(5,5,5);k=7
A=[[int(i==j)for j in range(n)]for i in range(n)]
B=bitsrows(['01100','01011','01000','00010','01110'])
C=bitsrows(['10010','01001','00010','00001','11000'])
D=bitsrows(['10000','00000','00000','00000','00000'])
E=bitsrows(['00000','00000','00000','00000','00001'])
T=tuple(v for S in [A,B,C,D,E]for row in S for v in row)
assert K.rank(fcomm(A,B,C,0b11))==5
assert F.selected(T,d,k) is None
assert all(K.rank(K.mat(T,K.mapK(d,ax,bax)))<=k*(d[ax]-1)for ax,bax in it.permutations(range(3),2))
# Strong example original axes, cyclic permutations of shape.
cases=checks=rejects=0;maxbits=0;outputs=[]
for ax in range(3):
    # Move slice axis from 0 to ax, preserve ordering of other axes.
    def idx(z):
        i=z[ax];j,h=[z[b]for b in range(3)if b!=ax]
        return i*n*n+j*n+h
    U=tuple(T[idx(z)]for z in it.product(range(n),repeat=3))
    p=cert(U,d,k,ax,(0,1,2));assert p is not None
    v,mon,G,pkt,m,f,H,I,J=p
    for _ in range(5):
        x=[rng.getrandbits(m)for i in range(v)]
        assert P.evalg(G,x+[0]*(len(T)+v),f)==0
        assert P.evalg(G,x+R.eval_p(U,mon,x,f),f)==1
        bad=G+[(1,0,0),(3,len(G)-1,len(G))]
        assert P.evalg(bad,x+[0]*(len(T)+v),f)==1
        checks+=1;rejects+=1
    cases+=1;maxbits=max(maxbits,len(pkt));outputs.append((len(G),R.syn_degree(G),m,len(pkt)))
# Actual planted generic and singular slices: H rank restriction holds
# even when A singular (polynomial identity by generic patch argument).
safe=sing=0
for n,k in [(2,2),(3,3),(3,4),(4,4),(4,5),(5,6),(5,7)]:
    d=(3,n,n)
    for _ in range(12):
        v,mon=R.dims_eq(d,k);x=[rng.getrandbits(1)for i in range(v)]
        T=tuple(R.sumxor(x[a]&x[b]&x[c]for a,b,c in ts)for ts in mon)
        A,B,C=values(T,slices(T,d,0,(0,1,2)));H=fcomm(A,B,C,0b11)
        assert K.rank(H)<=2*(k-n)
        assert cert(T,d,k,0,(0,1,2))is None
        safe+=1;sing+=F.Z.detval(A,0b11)==0
print('new Strassen axes',cases,'exact comm rank5 threshold4','identity pairs',checks,'mutated rejects',rejects,'max paid bits',maxbits,'planted safe incl singular',safe,sing,'gates degree m bits',outputs)
