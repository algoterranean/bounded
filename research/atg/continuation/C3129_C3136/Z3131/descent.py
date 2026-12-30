"""Actual supplied extension Strassen witness, normalized in GF4,
gatewise descent to original binary ROOT3063 IPS circuit."""
from pathlib import Path
import itertools as it,random,sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3097_C3104/Z3099'))
import diagonal as Z
R=Z.R;P=Z.P;DAG=Z.DAG
rng=random.Random(3131)
# Original nested representation, exact linear encoder/cursor decoder.
# Differential tests against original functions (not just own parser).
oldenc,olddec=P.enc,P.dec
def enc(ws):
    out=[]
    for w in ws:out.extend([1]*len(w));out.append(0);out.extend(w)
    out.extend([1]*(len(ws)+1));return tuple(out)
def dec(w):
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
    ws=[tuple(rng.randrange(2)for _ in range(rng.randrange(20)))for _ in range(rng.randrange(12))]
    q=oldenc(ws);assert enc(ws)==q and dec(q)==olddec(q)
    for _ in range(10):
        w=tuple(rng.randrange(2)for _ in range(rng.randrange(80)))
        assert dec(w)==olddec(w)
P.enc=enc;P.dec=dec
# Generic explicit coefficient-field arithmetic. For the proof circuit,
# each extension polynomial is a tuple of binary DAG node IDs.
class EDAG:
    def __init__(self,v,m,f):
        assert P.irr(f,m)
        self.d=DAG(v);self.m=m;self.f=f
        self.z=(self.d.z,)*m;self.o=(self.d.o,)+(self.d.z,)*(m-1)
        self.X=[(x,)+(self.d.z,)*(m-1)for x in self.d.X]
        self.mu=[[P.mul(1<<i,1<<j,f)for j in range(m)]for i in range(m)]
    def const(self,v):return tuple(self.d.o if (v>>i)&1 else self.d.z for i in range(self.m))
    def add(self,a,b):return tuple(self.d.add(x,y)for x,y in zip(a,b))
    def mul(self,a,b):
        terms=[[]for _ in range(self.m)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                if x==self.d.z or y==self.d.z:continue
                u=self.d.mul(x,y)
                for h in range(self.m):
                    if self.mu[i][j]>>h&1:terms[h].append(u)
        return tuple(self.d.sum(ts)for ts in terms)
    def sum(self,L):
        out=self.z
        for a in L:out=self.add(out,a)
        return out
    def dot(self,A,B):return self.sum(self.mul(a,b)for a,b in zip(A,B))
    def cp(self,M):
        n=len(M)
        if not n:return [self.o]
        a=M[0][0];R=M[0][1:];v=[row[0]for row in M[1:]];Q=[row[1:]for row in M[1:]]
        q=[self.o,a]
        for i in range(n-1):
            q.append(self.dot(R,v))
            if i<n-2:v=[self.dot(row,v)for row in Q]
        c=self.cp(Q)
        return [self.sum(self.mul(q[i-j],c[j])for j in range(min(i+1,n)))for i in range(n+1)]
    def det(self,M):return self.cp(M)[-1]
def fold(L,add,z):
    for x in L:z=add(z,x)
    return z
def mm(A,B,add,mul,z):
    return [[fold((mul(a,b)for a,b in zip(row,col)),add,z)for col in zip(*B)]for row in A]
def madd(A,B,add):return [[add(a,b)for a,b in zip(r,s)]for r,s in zip(A,B)]
def adj(A,det):
    n=len(A)
    return [[det([[A[i][j]for j in range(n)if j!=h]for i in range(n)if i!=k])for k in range(n)]for h in range(n)]
def comm(A,B,C,add,mul,z,det):
    J=adj(A,det)
    return madd(mm(mm(B,J,add,mul,z),C,add,mul,z),mm(mm(C,J,add,mul,z),B,add,mul,z),add)
def slices(T,n,q,d,add,mul,z):
    return [[fold((mul(q[h],T[h*n*n+i*n+j])for h in range(d)),add,z)for j in range(n)]for i in range(n)]
def form(T,n,Q,f):
    add=lambda a,b:a^b;mul=lambda a,b:P.mul(a,b,f)
    A,B,C=(slices(T,n,q,len(q),add,mul,0)for q in Q)
    return A,comm(A,B,C,add,mul,0,lambda M:Z.detval(M,f))
def inv(a,f):
    assert a
    m=f.bit_length()-1
    return next(i for i in range(1,1<<m)if P.mul(a,i,f)==1)
# Strict all binary combinations singular. GF4 primitive alpha=2.
n=5;dim=(3,n,n);k=n;f=0b111;m=2
S0=[[int(i==j and i!=1)for j in range(n)]for i in range(n)]
S1=[[int(i==j and i in (1,2)or i==3 and j==4)for j in range(n)]for i in range(n)]
S2=[[int(i==4 and j==3)for j in range(n)]for i in range(n)]
T=tuple(v for M in (S0,S1,S2)for row in M for v in row)
for q in it.product((0,1),repeat=3):
    A=slices(T,n,q,3,lambda a,b:a^b,lambda a,b:a&b,0)
    assert Z.detval(A,0b11)==0
# Strict example can be arbitrarily transformed over binary outer basis:
# no binary combination here; proof only for nominated square-slice mode.
Q=((1,2,0),(0,2,0),(0,0,1))
A,H=form(T,n,Q,f);da=Z.detval(A,f);assert da
# k=n so required minor size one.
i,j=next((i,j)for i in range(n)for j in range(n)if H[i][j]);δ=H[i][j];u=inv(δ,f)
assert P.mul(δ,u,f)==1
v,mon=R.dims_eq(dim,k);D=EDAG(v+len(mon)+v,m,f);X=D.X
base=[D.sum(D.mul(D.mul(X[a],X[b]),X[c])for a,b,c in ts)for ts in mon]
plus=[D.add(h,X[v+s])for s,h in enumerate(base)]
QQ=[[D.const(c)for c in q]for q in Q]
def hh(W):
    A,B,C=(slices(W,n,q,3,D.add,D.mul,D.z)for q in QQ)
    return comm(A,B,C,D.add,D.mul,D.z,D.det)[i][j]
out=D.mul(D.const(u),D.add(hh(plus),hh(base)))
# Constant basis coordinate lambda(1)=1, no extension coefficient left.
z=D.d.add(out[0],D.d.z);assert z==len(D.d.G)-1
G=D.d.G;deg=R.syn_degree(G);assert deg<=3*(n+1)
db=max(1,3*deg);mt=max(4,(db+1).bit_length()+3)
ft=next((1<<mt)|j for j in range(1,1<<mt,2)if P.irr((1<<mt)|j,mt));assert(1<<mt)>8*db
raw=P.code(G);assert P.parser(raw,v+len(mon)+v)==G
pkt=P.enc([raw,P.bits(ft,mt+1)]);assert P.dec(pkt)==[raw,P.bits(ft,mt+1)]
tests=0
for _ in range(15):
    x=[rng.getrandbits(mt)for _ in range(v)]
    assert P.evalg(G,x+[0]*(len(T)+v),ft)==0
    assert P.evalg(G,x+R.eval_p(T,mon,x,ft),ft)==1
    bad=G+[(1,0,0),(3,len(G)-1,len(G))]
    assert P.evalg(bad,x+[0]*(len(T)+v),ft)==1;tests+=1
# Independent structure constants tests across coefficient degrees1..4.
cc=0
for m,f in [(1,0b11),(2,0b111),(3,0b1011),(4,0b10011)]:
    assert P.irr(f,m)
    for a,b in it.product(range(1<<m),repeat=2):
        z=0
        for i,j in it.product(range(m),repeat=2):
            if (a>>i&1)and(b>>j&1):z^=P.mul(1<<i,1<<j,f)
        assert z==P.mul(a,b,f);cc+=1
print('new extension Strassen exact', '8 binary slices singular','GF4 detA',da,'selected H',i,j,δ,'normalized inverse',u,'binary gates',len(G),'degree',deg,'test field',mt,'packet bits',len(pkt),'identity pairs',tests,'mutated rejects',tests,'structure constants checks',cc)
