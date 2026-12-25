"""Actual native verifier affine jets, high derivatives, and rank certificate controls."""
import itertools, random, pathlib,sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
rng=random.Random(442)
def parity(x):return x.bit_count()%2
def word(x,m):return ''.join(str(x>>j&1) for j in range(m))
def affine(a,b,z):
 for j,x in enumerate(b):
  if z>>j&1:a^=x
 return a
def rank(a):
 piv={}
 for x in a:
  while x:
   p=x.bit_length()-1
   if p not in piv:piv[p]=x;break
   x^=piv[p]
 return len(piv)
def derivative(vals,I,y):
 z=I;v=0
 while True:
  v^=vals[y^z]
  if z==0:return v
  z=(z-1)&I
def find(vals,r,h,z):
 I=0;y=z
 for _ in range(r+1):
  assert derivative(vals,I,y)==1 and derivative(vals,I,0)==0
  pre=0
  for i in range(h):
   if y>>i&1:
    nxt=pre|(1<<i)
    if derivative(vals,I,nxt):
     I|=1<<i;y=pre;break
    pre=nxt
  else:raise AssertionError
 assert I.bit_count()==r+1 and not I&y and derivative(vals,I,y)==1
 return I,y
def coefs(vals,h):
 c=vals[:]
 for i in range(h):
  for j in range(1<<h):
   if j>>i&1:c[j]^=c[j^(1<<i)]
 return c
N=0;escapes=0;bounds=0;constructed=0
for h in range(2,9):
 m=h+3
 for k in range(60):
  b=[1<<i ^rng.randrange(1<<3)<<h for i in range(h)];a=rng.randrange(1<<m)
  # Generate actual positive syntax with a chosen true witness, so all trials include real formula checks.
  zstar=rng.randrange(1<<h);w=affine(a,b,zstar);C=[]
  for _ in range(rng.randrange(1,12)):
   cl=[]
   for _ in range(rng.randrange(1,4)):
    idx=rng.randrange(m);cl.append((idx+1)*(1 if rng.randrange(2) else -1))
   if all(bool(w>>(abs(l)-1)&1)!=(l>0) for l in cl):
    j=rng.randrange(len(cl));l=cl[j];cl[j]=-l
   C.append(cl)
  C.append([m,-m]) # actual maximal-name certificate
  F=cnf(C);vals=[int(V(F,word(affine(a,b,z),m))) for z in range(1<<h)]
  assert vals[zstar]
  coeff=coefs(vals,h);D=max(j.bit_count() for j,x in enumerate(coeff) if x)
  row=[sum(((b[i]>>j)&1)<<i for i in range(h)) for j in range(m)]
  involved={abs(l)-1 for cl in C for l in cl}
  assert D<=rank([row[j] for j in involved]);bounds+=1
  for r in range(1,min(4,h)):
   if all(not vals[z] for z in range(1<<h) if z.bit_count()<=r):
    assert D>r;find(vals,r,h,zstar);escapes+=1
  N+=1
 # Deliberate degree escapes with actual unit-pin formula whose only chart solution has weight r+1.
 for r in range(1,min(4,h)):
  C=[[j+1 if j<=r else -(j+1)] for j in range(h)]+[[m,-m]]
  F=cnf(C);vals=[int(V(F,word(z,m))) for z in range(1<<h)]
  z=(1<<(r+1))-1
  assert vals[z] and all(not vals[x] for x in range(1<<h) if x.bit_count()<=r)
  find(vals,r,h,z);constructed+=1
print("PI198 actual affine CNF truth functions",N,"span upper certificates",bounds,"random derivative escapes",escapes,"constructed true high-degree escapes",constructed)
