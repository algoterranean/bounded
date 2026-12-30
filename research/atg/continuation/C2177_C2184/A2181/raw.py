from pathlib import Path
from itertools import product
A={};exec((Path(__file__).resolve().parents[2]/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
def bits(v):return [1<<i for i in range(v.bit_length()) if v>>i&1]
def lift(v):return sum(3<<(2*i) for i in range(v.bit_length()) if v>>i&1)
def enc_gate(V):
 return [[(v,b^1) for v,b in zip(V,a)] for a in product((0,1),repeat=3) if sum(a)%2]
def encode(n,rows):
 F=[];k=n
 for v,b in rows:
  V=bits(v)
  if not V:
   if b:F.append([])
   continue
  a=V[0]
  for x in V[1:]:
   z=1<<k;k+=1;F+=enc_gate((a,x,z));a=z
  F.append([(a,b)])
 return k,F
def gates(F):
 E=[];i=0
 while i<len(F):
  if i+4<=len(F):
   block=F[i:i+4];V=sorted({v for cl in block for v,b in cl})
   if len(V)==3 and all(v>0 and v&(v-1)==0 for v in V) and sorted(tuple(sorted(c)) for c in block)==sorted(tuple(sorted(c)) for c in enc_gate(V)):
    E.append((sum(V),0,tuple(range(i,i+4))));i+=4;continue
  i+=1
 return E
def gen(P,F):
 E=gates(F);rows=[(v,b) for v,b,J in E];out=[]
 for c in P:
  L=[(lift(v),b^1) for v,b in c]+rows
  if not A['consistent'](L):out.append(-1);continue
  j=next((i for i,cl in enumerate(F) if all(not A['consistent'](L+[l]) for l in cl)),None)
  if j is None:return None
  out.append(j)
 return out
def check(P,F,q):
 if q is None or len(q)!=len(P):return False
 E=gates(F);rows=[(v,b) for v,b,J in E]
 for c,j in zip(P,q):
  L=[(lift(v),b^1) for v,b in c]+rows
  if j==-1:
   if A['consistent'](L):return False
  elif not 0<=j<len(F) or any(A['consistent'](L+[l]) for l in F[j]):return False
 return True
def exact(n,P,F,q):
 assert check(P,F,q);X=A['Cert'](n,F);R=X.R;E=gates(F)
 for v,b,J in E:assert R.plus(*(X.ps[n+j] for j in J))==R.lin(v,b)
 for c,j in zip(P,q):
  L=[(lift(v),b^1) for v,b in c];extra=[(v,b) for v,b,J in E]
  e=X.deriv(L+extra,(0,1)) if j==-1 else X.local_pair(L+extra,j)
  pref=X.delta(L)
  for v,b,J in E:
   e=X.vp(e,{n+j:pref for j in J});pref=R.mul(pref,R.lin(v,b^1))
  assert X.calc(e)==X.delta(L)
 return len(E),X.local
def sat(F,x):return all(any((x&v).bit_count()%2==b for v,b in c) for c in F)
def phi(x,m):return sum((((x>>(2*i))^(x>>(2*i+1)))&1)<<i for i in range(m))
P=[[(1,1),(2,1)],[(1,0),(4,1)]];n,F=encode(6,[(15,1),(51,0)]);q=gen(P,F)
assert check(P,F,q);print('raw',n,len(F),q,exact(n,P,F,q));s=[x for x in range(1<<n) if sat(F,x)];assert s and all(sat(P,phi(x,3)) for x in s);print('raw valid ambient assignments',len(s))
bad=F[:1]+F[2:];assert not check(P,bad,q)
