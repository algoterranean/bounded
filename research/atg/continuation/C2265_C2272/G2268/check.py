"""Actual monochromatic transfer truncation, modular triangular minors, raw/Q chart."""
from pathlib import Path
from itertools import product,combinations
from math import prod
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2233_C2240/G2236/check.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2236)')[0],env)
Q,N,yes,packet=map(env.get,('Q','N','yes','packet'))
def mm(A,B,M=None):
 R=[[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
 return [[x%M for x in r]for r in R] if M else R
def add(A,B,M):return [[(x+y)%M for x,y in zip(a,b)]for a,b in zip(A,B)]
def eye(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def zero(n):return [[0]*n for _ in range(n)]
def transfer(E,M):
 n=len(E);A=zero(n);P=eye(n)
 for j in range(1,n):P=mm(P,E,M);A=add(A,P,M)
 return A
def rank(A,p):
 A=[[x%p for x in r]for r in A];r=0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]),None)
  if i is None:continue
  A[i],A[r]=A[r],A[i];v=pow(A[r][j],-1,p);A[r]=[a*v%p for a in A[r]]
  for k in range(r+1,len(A)):
   v=A[k][j];A[k]=[(a-v*b)%p for a,b in zip(A[k],A[r])]
  r+=1
 return r
def paths(A,B,M):
 n=len(A)
 # Enumerate nonempty alternating monochromatic run sequences, not every
 # original path. Each transfer entry already sums all same-color paths.
 def step(i,c,us,ws,v):
  if i==n-1:
   yield us,ws,v;return
  for j in range(i+1,n):
   w=(A if c==0 else B)[i][j]%M
   if w:
    yield from step(j,c^1,us+((i,j,w),) if c==0 else us,ws+((i,j,w),) if c==1 else ws,v*w%M)
 for c in (0,1):yield from step(0,c,(),(),1)
def check_ordered_minors(rows,T,p,s,r):
 # A run sequence is disjoint in topological order. Unit-weight segments
 # form upper triangular minor with unit diagonal.
 us=[(i,j,w) for i,j,w in rows if w%p]
 assert len(us)<=r
 for a,(i,j,w) in enumerate(us):
  for k,l,v in us[:a]:assert T[i][l]==0 # i>l or i=l, strict triangular
 if len(rows)>=r+s:assert prod(w for i,j,w in rows)%(p**s)==0
rng=random.Random(2268);systems=terms=nonzero=aliases=0
for p in (2,3,5):
 for s in (1,2,3):
  M=p**s
  for _ in range(40):
   n=rng.randrange(3,9)
   EA=[[rng.randrange(M) if i<j and rng.randrange(2) else 0 for j in range(n)]for i in range(n)]
   EB=[[rng.randrange(M) if i<j and rng.randrange(2) else 0 for j in range(n)]for i in range(n)]
   A=transfer(EA,M);B=transfer(EB,M)
   ra,rb=rank(A,p),rank(B,p)
   assert ra==rank(EA,p) and rb==rank(EB,p)
   total=0;short=0
   for u,w,z in paths(A,B,M):
    check_ordered_minors(u,A,p,s,ra);check_ordered_minors(w,B,p,s,rb)
    if len(u)+len(w)>=ra+rb+s:assert z==0
    if len(u)<ra+s and len(w)<rb+s:short+=z
    total+=z;terms+=1;nonzero+=bool(z);aliases+=not bool(z)
   assert total%M==short%M==transfer(add(EA,EB,M),M)[0][-1]
   systems+=1
print('random modular transfer systems',systems,'run terms',terms,'nonzero',nonzero,'zero-product aliases',aliases,flush=True)
# Exact module factor-rank example: row-colored adjacency supported on
# r selected source vertices, hence exact width <=r at every modulus.
samples=0
for M in (2,4,8,9,27):
 for n in range(4,10):
  for _ in range(20):
   active=set(rng.sample(range(n-1),2));r=len(active)
   EA=[[rng.randrange(M) if i in active and i<j else 0 for j in range(n)]for i in range(n)]
   EB=[[rng.randrange(M) if i<j else 0 for j in range(n)]for i in range(n)]
   A=transfer(EA,M);B=transfer(EB,M)
   # actual factorization A=EA(I+A), row selector factor via active rows.
   assert A==mm(EA,add(eye(n),A,M),M)
   U=[[int(i==j) for j in sorted(active)]for i in range(n)]
   V=[A[i]for i in sorted(active)]
   assert mm(U,V,M)==A
   for u,w,z in paths(A,B,M):
    if len(u)>r:assert z==0
    samples+=1
print('exact ring row-factor path terms',samples,flush=True)
# Sharp mod-p-only bound (r units and s-1 nonunits on single alternating chain).
for p in (2,3,5):
 for r in range(3):
  for s in range(1,6):
   a=r+s-1
   if not a:continue
   n=2*a;M=p**s;EA=zero(n);EB=zero(n)
   for j in range(a):EA[2*j][2*j+1]=1 if j<r else p
   for j in range(a-1):EB[2*j+1][2*j+2]=1
   A=transfer(EA,M);B=transfer(EB,M);ps=list(paths(A,B,M))
   assert rank(A,p)==r and len(ps)==1 and len(ps[0][0])==a and ps[0][2]==p**(s-1)
print('sharp opposite-unit threshold chains PASS',flush=True)
# Genuine raw chart: two row-varying unit clauses, fixed nonlinear remainder.
# Row label f specifies first two bits; column w carries all witness bits.
# Fixed remainder includes (x2 or x3), (not x2 or x4), ... .
def raw_formula(f,n):
 return N.encode_formula(tuple(((i,b),) for i,b in enumerate(f))+
  tuple(((j,1),((j+1)%n,1)) for j in range(2,n))+
  (((2,0),(n-1,1)),))
def fixed_suffix(w):
 n=len(w);return int(all(w[j] or w[(j+1)%n] for j in range(2,n)) and (not w[2] or w[-1]))
# one row-owned transition source per varying clause, all other weights
# witnessed private. For each unit row choice, branch through chosen sign.
# Graph vertices 0→{1,2}→3→{4,5}→6→7 suffix.
def chart(f,w,M):
 EA=zero(8);EB=zero(8)
 for a in (0,1):
  EA[0][1+a]=int(f[0]==a);EB[1+a][3]=int(w[0]==a)
  EA[3][4+a]=int(f[1]==a);EB[4+a][6]=int(w[1]==a)
 EB[6][7]=fixed_suffix(w)
 A=transfer(EA,M);B=transfer(EB,M)
 assert A==mm([[int(i==0),int(i==3)]for i in range(8)],[A[0],A[3]],M)
 return transfer(add(EA,EB,M),M)[0][7]
E,parsed=yes();rawtests=full=reuse=0
for n in (4,6,8):
 M=[]
 for f in product((0,1),repeat=2):
  raw=raw_formula(f,n);row=[];rec=None
  for w in product((0,1),repeat=n):
   t=int(N.raw_verify(raw,w));assert t==chart(f,w,2)==chart(f,w,4);rawtests+=1;row.append(t)
   if t and n==4:
    if rec is None:rec=packet(E,parsed,raw,w);full+=1
    else:
     z=replace(rec,assignment=Q.mark(w));assert z.trace is rec.trace and z.clock is rec.clock and N.raw_verify(raw,Q.unmark(z.assignment));reuse+=1
  M.append(row)
 assert rank(M,2)==4
 print('actual raw bounded transfer chart n',n,'rows',4,'columns',1<<n,'rank',rank(M,2),flush=True)
print('actual raw Val controls',rawtests,'full old Q',full,'same-record substitutions',reuse,flush=True)
# Actual historical equality chain: row monochromatic transfer rank grows
# when row all zero (row weights 1+f_i=1), despite one accumulator.
for n in range(1,7):
 E0=zero(n+1)
 for j in range(n):E0[j][j+1]=1
 assert rank(transfer(E0,2),2)==n
print('actual unit-equality chain row transfer ranks 1..6',flush=True)
# Sharp p=2 precision product is a genuine raw witness multiplicity:
# s-1 independently free primary bits and one forced true bit.
count_checks=count_q=0
for s in range(2,6):
 raw=N.encode_formula((((0,1),),)+tuple(((i,0),(i,1)) for i in range(1,s)))
 good=[w for w in product((0,1),repeat=s) if N.raw_verify(raw,w)]
 assert len(good)==1<<(s-1)
 count_checks+=1<<s
 # r=1 unit row segment plus s-1 real binary choice counts; one path.
 a=s;n=2*a;M=1<<s;EA=zero(n);EB=zero(n)
 for j in range(a):EA[2*j][2*j+1]=1 if j==0 else 2
 for j in range(a-1):EB[2*j+1][2*j+2]=1
 A=transfer(EA,M);B=transfer(EB,M)
 ps=list(paths(A,B,M));assert rank(A,2)==1 and ps[0][2]==len(good)
 rec=packet(E,parsed,raw,good[0]);count_q+=1
print('actual affine witness multiplicity sharp chain raw checks',count_checks,'full old Q',count_q,flush=True)
# Actual historical parser edge-coefficient provenance diagnostic from
# unchanged ROOT2215 circuit and G2260 integer ANFs, not invented graph.
p=C/'C2209_C2216/ROOT2215/check.py';Penv={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2215)')[0],Penv)
p=C/'C2257_C2264/G2260/check.py';Aenv={'__file__':str(p)}
exec(p.read_text().split('P=Q.P;q=1')[0],Aenv)
anf=Aenv['anf']
emit0=Penv['Circuit'].emit;Penv['Circuit'].emit=lambda self,o: () # gate-provenance only; actual raw parser separately checked
T,m=11,2;c,F,t,o=Penv['parser'](T,m)
deps=[1]*(3*T)+[2]*m+[0]*6;terms=[]
# source gate i; target gate j. Primary RHS collapsed as source -1.
for i,(ins,fn) in enumerate(c.g):
 mask=0
 for id0 in ins:mask|=deps[id0]
 deps.append(mask)
 for S,v in enumerate(anf(fn,len(ins))):
  if not v:continue
  ids=[j for j in range(len(ins)) if S>>j&1]
  if not ids:terms.append((-1,i,(),v,0));continue
  lead=max(ids,key=lambda j:ins[j]);wire=ins[lead]
  coeff=tuple(ins[j] for j in ids if j!=lead or wire<c.n)
  dm=0
  for a in coeff:dm|=deps[a]
  terms.append((wire-c.n if wire>=c.n else -1,i,coeff,v,dm))
need={t-c.n}
for a,b,cs,v,dm in reversed(terms):
 if b in need and a>=0:need.add(a)
live=[z for z in terms if z[1] in need]
raws=[N.encode_formula((((0,s),),((1,t),))) for s,t in product((0,1),repeat=2)]
ws=list(product((0,1),repeat=2))
prim=[tuple(f)+w+(1,0,0,0,0,0) for f in raws for w in ws]
xs=[c.assignment(x) for x in prim]
mixed=[]
for a,b,cs,v,dm in live:
 vals=[v*prod(x[j] for j in cs) for x in xs]
 found=None
 for i,k in combinations(range(4),2):
  for j,l in combinations(range(4),2):
   diff=vals[4*i+j]-vals[4*i+l]-vals[4*k+j]+vals[4*k+l]
   if diff%2:found=(i,k,j,l,diff);break
  if found:break
 if found:mixed.append((a,b,cs,v,vals,found,dm))
assert mixed and any(z[-1]==3 for z in mixed)
print('actual parser live linearized parallel terms',len(live),'constant/row/column/mixed',tuple(sum(z[-1]==i for z in live)for i in range(4)),'nonadditive actual cross terms',len(mixed),'example',mixed[0],flush=True)
for f,w,x in ((raws[i],ws[j],xs[4*i+j]) for i,j in product(range(4),repeat=2)):
 assert x[t]==Q.N.raw_verify(f,w)
F=emit0(c,o);z=xs[0]
assert N.raw_verify(F,z)
rec=packet(E,parsed,F,z)
a,b,cs,v,vals,quad,dm=mixed[0]
assert v*prod(Q.unmark(rec.assignment)[j] for j in cs)==vals[0]
print('actual parser nonadditive coefficient baseline full old Q',1,'raw bits',len(F),'verified parser cells',16,flush=True)
