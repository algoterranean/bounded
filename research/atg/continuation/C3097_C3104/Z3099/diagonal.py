"""Exact paid division-free Berkowitz determinant IPS for diagonal
order3 rank lower bound. Native arithmetic packet checker ROOT3063."""
from pathlib import Path
import itertools,random,sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3057_C3064/ROOT3063'))
import controls as R
P=R.P
rng=random.Random(3099)
class DAG:
    def __init__(self,n):
        self.G=[]
        self.z=self.g(0);self.o=self.g(1);self.X=[self.g(2,j) for j in range(n)]
    def g(self,op,a=0,b=0):
        self.G.append((op,a,b));return len(self.G)-1
    def add(self,a,b):return self.g(3,a,b)
    def mul(self,a,b):return self.g(4,a,b)
    def sum(self,L):
        acc=self.z
        for a in L:acc=self.add(acc,a)
        return acc
    def dot(self,A,B):return self.sum(self.mul(a,b) for a,b in zip(A,B))
    def cp(self,M):
        # char2 Berkowitz: monic charpoly coeffs of M via lower right B.
        n=len(M)
        if not n:return [self.o]
        a=M[0][0];R=M[0][1:];v=[row[0] for row in M[1:]];B=[row[1:] for row in M[1:]]
        q=[self.o,a]
        for i in range(n-1):
            q.append(self.dot(R,v))
            if i<n-2:v=[self.dot(row,v) for row in B]
        c=self.cp(B)
        return [self.sum(self.mul(q[i-j],c[j]) for j in range(min(i+1,n))) for i in range(n+1)]
    def det(self,M):return self.cp(M)[-1]
def diag_cert(d,k):
    n,mon=R.dims_eq((d,d,d),k)
    C=DAG(n+len(mon)+n);X=C.X
    Rm=[[C.sum(C.mul(C.mul(X[a],X[b]),X[c]) for a,b,c in mon[i*d*d+j*d+j]) for j in range(d)] for i in range(d)]
    RY=[[C.add(Rm[i][j],X[n+i*d*d+j*d+j]) for j in range(d)] for i in range(d)]
    z=C.add(C.det(RY),C.det(Rm));assert z==len(C.G)-1
    return n,mon,C.G
# Independent small determinant evaluation by permutation sum (char2).
def detval(M,f):
    n=len(M);acc=0
    for p in itertools.permutations(range(n)):
        z=1
        for i,j in enumerate(p):z=P.mul(z,M[i][j],f)
        acc^=z
    return acc
cc=checks=rejects=minor=0;rows=[]
for d in range(1,6):
    k=d-1;T=tuple(int(i==j==h) for i,j,h in itertools.product(range(d),repeat=3))
    n,mon,G=diag_cert(d,k);q=P.code(G);assert P.parser(q,n+len(mon)+n)==G
    D=3*R.syn_degree(G);m=max(4,(D+1).bit_length()+3);f=P.getirr(m)
    assert P.irr(f,m) and (1<<m)>8*D
    packet=P.enc([q,P.bits(f,m+1)]);assert P.dec(packet)==[q,P.bits(f,m+1)]
    for _ in range(12):
        x=[rng.getrandbits(m) for _ in range(n)]
        assert P.evalg(G,x+[0]*(len(mon)+n),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
        bad=G+[(1,0,0),(3,len(G)-1,len(G))]
        assert P.evalg(bad,x+[0]*(len(mon)+n),f)==1
        checks+=1;rejects+=1
        # rank-deficient minor and Berkowitz on independent dense matrices.
        M=[[R.sumxor(P.mul(P.mul(x[a],x[b],f),x[c],f) for a,b,c in mon[i*d*d+j*d+j]) for j in range(d)] for i in range(d)]
        assert detval(M,f)==0
        C=DAG(d*d);A0=[[C.X[i*d+j] for j in range(d)] for i in range(d)];z=C.det(A0)
        assert z==len(C.G)-1
        a=[rng.getrandbits(m) for _ in range(d*d)]
        assert P.evalg(C.G,a,f)==detval([a[i*d:(i+1)*d] for i in range(d)],f)
        minor+=2
    cc+=1;rows.append((d,k,len(G),m,D,len(packet)))
print('new diagonal Berkowitz full IPS cases',cc,'extension test pairs',checks,'mutated rejects',rejects,'independent determinant controls',minor,'(d,k,gates,m,D,bits)',rows)

# Tiny actual sparse PCR witness for the d=2,k=1 system, no extension
# or circuit-polynomial line. Native ConePack records pay each monomial.
n,mon=R.dims_eq((2,2,2),1)
def canon(M):
    a=set()
    for z in M:
        z=tuple(sorted(z))
        if z in a:a.remove(z)
        else:a.add(z)
    return frozenset(a)
T=tuple(int(i==j==h) for i,j,h in itertools.product(range(2),repeat=3))
axioms=[canon(ts+([()] if t else [])) for t,ts in zip(T,mon)]
# include full Garlik-style Boolean and complement axioms over 2n vars.
axioms += [canon([(j,j),(j,)]) for j in range(2*n)]
axioms += [canon([(j,),(j+n,),()]) for j in range(n)]
lines=[];rec=[]
def ax(i):lines.append(axioms[i]);rec.append((0,i,0));return len(lines)-1
def mul(i,j):lines.append(canon(z+(j,) for z in lines[i]));rec.append((1,i,j));return len(lines)-1
def add(i,j):lines.append(lines[i]^lines[j]);rec.append((2,i,j));return len(lines)-1
# p11=r11+1; p12=r12; p21=r21; p22=r22+1.
i=ax(0);j=ax(3);k=ax(4);l=ax(7)
for v in mon[7][0]:i=mul(i,v) # p11 * r22
for v in mon[4][0]:j=mul(j,v) # p12 * r21
end=add(add(i,j),l);assert lines[end]==frozenset([()])
def nat(a):return tuple((a>>j)&1 for j in range(a.bit_length()))
def num(w):
    a=sum(b<<j for j,b in enumerate(w));assert nat(a)==w
    return a
def proof(rows,lines):
    return P.enc([P.enc([nat(t),nat(i),nat(j),P.enc([P.enc([nat(x) for x in z]) for z in sorted(c)])]) for (t,i,j),c in zip(rows,lines)])
def verify(w):
    hist=[]
    try:
        for row in P.dec(w):
            t,i,j,c=P.dec(row);t,i,j=map(num,(t,i,j))
            L=[tuple(map(num,P.dec(z))) for z in P.dec(c)]
            assert all(tuple(sorted(z))==z and all(v<2*n for v in z) for z in L) and len(set(L))==len(L)
            c=frozenset(L)
            if t==0:assert i<len(axioms) and c==axioms[i]
            elif t==1:assert i<len(hist) and j<2*n and c==canon(z+(j,) for z in hist[i])
            elif t==2:assert max(i,j)<len(hist) and c==hist[i]^hist[j]
            else:return False
            hist.append(c)
        return hist[-1]==frozenset([()])
    except (AssertionError,IndexError,TypeError,ValueError):return False
w=proof(rec,lines);assert verify(w) and not verify(w[:-1])
print('tiny d2 k1 explicit sparse PCR lines',len(lines),'distinct monomials',len(set().union(*lines)),'literal packed proof bits',len(w),'truncation reject')
