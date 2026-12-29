from pathlib import Path
import json,random
A={};exec((Path(__file__).resolve().parents[2]/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
def size(n,C):return len(json.dumps([n,C],separators=(',',':')).encode())
def lift(v):
 out=0;i=0
 while v:
  if v&1:out|=3<<(2*i)
  v>>=1;i+=1
 return out
def xor(V):
 r=0
 for v in V:r^=v
 return r
def phi(x,m):return sum((((x>>(2*i))^(x>>(2*i+1)))&1)<<i for i in range(m))
def well(n,C):return n>=0 and all(v>=0 and v.bit_length()<=n and b in (0,1) for cl in C for v,b in cl)
def screen(m,P,n,F):
 return well(m,P) and well(n,F) and n>=2*m and size(m,P)<=size(n,F) and n<=8*size(n,F)
def default(m,P,n,F):
 if not screen(m,P,n,F):return None
 out=[]
 for c in P:
  L=[(lift(v),b^1) for v,b in c]
  if not A['consistent'](L):out.append(-1);continue
  j=next((i for i,cl in enumerate(F) if all(not A['consistent'](L+[l]) for l in cl)),None)
  if j is None:return None
  out.append(j)
 return out
def checker(m,P,n,F,proof):
 if proof is None or not screen(m,P,n,F) or len(proof)!=len(P):return False
 for c,j in zip(P,proof):
  L=[(lift(v),b^1) for v,b in c]
  if j==-1:
   if A['consistent'](L):return False
  elif not 0<=j<len(F) or any(A['consistent'](L+[l]) for l in F[j]):return False
 return True
def exact(m,P,n,F,proof):
 assert checker(m,P,n,F,proof);X=A['Cert'](n,F);R=X.R
 for c,j in zip(P,proof):
  L=[(lift(v),b^1) for v,b in c]
  e=X.deriv(L,(0,1)) if j==-1 else X.local_pair(L,j)
  assert X.calc(e)==R.times(*(R.lin(lift(v),b) for v,b in c))
 return X.local
def sat(C,x):return all(any((x&v).bit_count()%2==b for v,b in c) for c in C)
def pull(P):return [[(lift(v),b) for v,b in c] for c in P]
def parity_strength(P):return [[(xor(lift(v) for v,b in c),xor(b^1 for v,b in c)^1)] for c in P]
def pad(m,P,n,F):
 while size(n,F)<size(m,P):F.append([(1,0),(1,1)])
 return F
P=[[(1,1),(2,1)],[(1,0),(4,1)]]
F=pad(3,P,6,parity_strength(P));proof=default(3,P,6,F);print('strict parity transport',P,F,proof);assert proof is not None and checker(3,P,6,F,proof)
assert any(sat(F,x) for x in range(64));assert all(not sat(F,x) or sat(P,phi(x,3)) for x in range(64));print('exact identity counts',exact(3,P,6,F,proof))
Fbad=pad(3,P,6,[[(lift(1),0)],[(lift(4),0)]])
assert default(3,P,6,Fbad) is None;assert not checker(3,P,6,Fbad,proof)
r=random.Random(2181);tot=[0,0,0,0]
for _ in range(80):
 m=3;n=6;P=[[(r.randrange(1,8),r.randrange(2)) for _ in range(r.randrange(1,4))] for _ in range(r.randrange(1,5))]
 F=pad(m,P,n,pull(P) if r.randrange(2) else parity_strength(P))
 q=default(m,P,n,F);assert checker(m,P,n,F,q)
 states=[x for x in range(1<<n) if sat(F,x)];assert all(sat(P,phi(x,m)) for x in states)
 tot[0]+=bool(states);tot[1]+=len(states);tot[2]+=exact(m,P,n,F,q)
 bad=list(q);bad[0]=len(F);assert not checker(m,P,n,F,bad);tot[3]+=1
print('80 generated transports ambientSAT,valid states,exact identities,mutations rejected',tot)
m=128;P=[[(1<<i,1),(1<<((i+1)%m),0)] for i in range(m)];F=pad(m,P,2*m,parity_strength(P))
q=default(m,P,2*m,F);assert checker(m,P,2*m,F,q)
print('large deterministic generator',m,len(P),len(q),size(m,P),size(2*m,F))
