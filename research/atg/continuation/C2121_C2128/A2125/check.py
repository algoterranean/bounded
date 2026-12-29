import itertools,random,importlib.util,sys
from pathlib import Path
s=importlib.util.spec_from_file_location('a2109',Path(__file__).resolve().parents[2]/'C2105_C2112/A2109/syndrome.py');B=importlib.util.module_from_spec(s);sys.modules[s.name]=B;s.loader.exec_module(B)
def xs(V):
 z=0
 for v in V:z^=v
 return z
def parity(x):return x.bit_count()&1
def bits(x):return [i for i in range(x.bit_length()) if (x>>i)&1]
def dimbasis(V):return B.basis(V)
def monomials(d,t):return [sum(1<<i for i in S) for r in range(min(t,d)+1) for S in itertools.combinations(range(d),r)]
def affine(L,V,n):
 base=B.solve(L)
 if base is None:return None
 piv={v.bit_length()-1 for v in dimbasis(v for v,b in L)}
 free=[i for i in range(n) if i not in piv]
 zero=[(v,0) for v,b in L]
 def image(x):return sum(parity(x&v)<<i for i,v in enumerate(V))
 gen=[image(B.solve(zero+[(1<<j,int(i==j)) for j in free])) for i in free]
 return image(base),dimbasis(gen)
def span_aff(a,M,t):
 if a is None:return ()
 base,G=a
 return dimbasis(phi(base^xs(S),M) for r in range(min(t,len(G))+1) for S in itertools.combinations(G,r))
def phi(x,M):return sum(int(x&s==s)<<i for i,s in enumerate(M))
def addphi(u,v,M):
 ix={s:i for i,s in enumerate(M)};out=0
 for k,s in enumerate(M):
  val=0;a=s
  while True:
   val^=((u>>ix[a])&(v>>ix[s^a])&1)
   if not a:break
   a=(a-1)&s
  out|=val<<k
 return out
def ann(Bs,m):
 piv={v.bit_length()-1 for v in dimbasis(Bs)};free=[i for i in range(m) if i not in piv]
 return [B.solve([(v,0) for v in Bs]+[(1<<j,int(i==j)) for j in free]) for i in free]
def span_eq(A,C):return len(dimbasis(A))==len(dimbasis(C))==len(dimbasis(list(A)+list(C)))
def mat(p,M):
 idx={s:i for i,s in enumerate(M)};D=len(M);z=0
 for k in bits(p):
  s=M[k];a=s
  while True:
   z^=1<<(idx[a]*D+idx[s^a])
   if not a:break
   a=(a-1)&s
 return z
def tensor(a,b,D):return xs(b<<(i*D) for i in bits(a))
def run(n,C,t,verify=True):
 P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);N=1<<d;M=monomials(d,t);D=len(M);checks=0
 def rec(i,parent,E):
  nonlocal checks
  children=[(W,rec(j,i,W)) for j,W in adj[i] if j!=parent]
  tab={q:((),set()) for q in range(1<<len(E))}
  for a in range(1<<len(H[i])):
   L=[(v,(a>>k)&1) for k,v in enumerate(H[i])]
   def label(W):return sum(parity(B.coeff(H[i],v)&a)<<k for k,v in enumerate(W))
   V=tuple(loc[i])
   S=dimbasis(v for l in C[i] for v in span_aff(affine(L+[l],V,n),M,t))
   R={r for r in range(N) if any(B.solve(L+[(v,(r>>k)&1) for k,v in enumerate(V)]+[l]) is not None for l in C[i])} if verify else set()
   if verify:assert span_eq(S,[phi(r,M) for r in R])
   for W,Q in children:
    Z,T=Q[label(W)];new=dimbasis(addphi(u,v,M) for u in S for v in Z)
    if verify:
     gen=[tensor(a,1<<j,D) for a in ann(S,D) for j in range(D)]+[tensor(1<<j,b,D) for b in ann(Z,D) for j in range(D)]
     assert span_eq(gen,gen+[mat(p,M) for p in ann(new,D)])
     R={r^q for r in R for q in T};assert span_eq(new,[phi(r,M) for r in R]);checks+=1
    S=new
   q=label(E);tab[q]=(dimbasis(list(tab[q][0])+list(S)),tab[q][1]|R)
  return tab
 Z,R=rec(0,-1,())[0]
 if verify:assert span_eq(Z,[phi(r,M) for r in R])
 sep=B.solve([(v,0) for v in Z]+[(phi(0,M),1)])
 if verify and sep is not None:assert 0 not in R and all(not parity(sep&phi(r,M)) for r in R)
 return sep is not None,d,checks,R
C=[[(1,0)],[(2,0)],[(3,1)]]
print('triangle',run(2,C,1))
M=monomials(2,1);assert span_eq([phi(x,M) for x in (1,2,3)],[phi(x,M) for x in (0,1,2,3)])
M=monomials(2,2);assert B.solve([(phi(x,M),0) for x in (1,2,3)]+[(phi(0,M),1)]) is not None
print('strict degree2 moment separation fixture support {1,2,3}')
r=random.Random(2125);tot=[0]*4;strict=None
for j in range(80):
 n=3;C=[[(r.randrange(8),r.randrange(2)) for _ in range(r.randrange(0,4))] for _ in range(r.randrange(1,6))]
 a=run(n,C,1);b=run(n,C,2);truth=any(all(any(parity(x&v)==q for v,q in c) for c in C) for x in range(1<<n));assert truth==(0 in b[3]);assert not a[0] or b[0];assert not b[0] or not truth
 tot=[tot[0]+a[0],tot[1]+b[0],tot[2]+a[2]+b[2],max(tot[3],b[1])]
 if b[0] and not a[0]:strict=C
print('80 random degree1,degree2,verified merges,max defect',tot,'strict formula',strict)
C=[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]]
a=run(4,C,1);b=run(4,C,2);assert not a[0] and b[0] and a[3]==b[3]=={1,2,3};print('strict actual formula',a,b)
