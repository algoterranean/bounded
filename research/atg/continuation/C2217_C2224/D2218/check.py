"""Actual ROOT2215 universal parser-count gadget with reversible affine
separator normalization, plus independent exact overlap/fiber algebra."""
from pathlib import Path
from collections import defaultdict,Counter
import itertools,random
P=Path(__file__).resolve().parents[2]
p=P/'C2209_C2216/ROOT2215/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,Circuit,parser,bits=(env[k] for k in ('Q','N','Circuit','parser','bits'))
rng=random.Random(2218)
def parity(a,x):return (a&x).bit_count()&1
def obs(rows,x):return tuple(parity(a,x) for a in rows)
def span(rows):
 H={0}
 for a in rows:H|={x^a for x in H}
 return H
def basis(H):
 rows=[];S={0}
 for a in sorted(H):
  if a not in S:rows.append(a);S|={x^a for x in S}
 assert S==set(H)
 return rows
def rnk(rows):return len(basis(span(rows)))
def factor(L,R,b,U,V):
 # Exact common quotient is measured by a basis H of row(L) ∩ row(R).
 H=basis(span(L)&span(R));j=len(H);r=rnk(L+R);k=b-r
 left={};right={};pairs=Counter()
 for x in range(1<<b):
  l,rr,h=obs(L,x),obs(R,x),obs(H,x)
  assert left.setdefault(l,h)==h and right.setdefault(rr,h)==h
  pairs[l,rr]+=1
 for l,hl in left.items():
  for rr,hr in right.items():
   assert pairs[l,rr]==((1<<k) if hl==hr else 0)
 la=defaultdict(int);ra=defaultdict(int)
 for l,h in left.items():la[h]+=U(l)
 for rr,h in right.items():ra[h]+=V(rr)
 direct=sum(U(obs(L,x))*V(obs(R,x)) for x in range(1<<b))
 fac=(1<<k)*sum(la[h]*ra[h] for h in set(la)|set(ra))
 assert direct==fac and j==rnk(L)+rnk(R)-r
 assert len(la)==len(ra)==1<<j
 return direct,j,k
checks=0;gain=0
for b in range(2,9):
 for trial in range(25):
  L=[rng.randrange(1<<b) for _ in range(rng.randrange(5))]
  R=[rng.randrange(1<<b) for _ in range(rng.randrange(5))]
  lu={obs(L,x):rng.randrange(6) for x in range(1<<b)}
  rv={obs(R,x):rng.randrange(6) for x in range(1<<b)}
  total,j,k=factor(L,R,b,lu.__getitem__,rv.__getitem__)
  assert j<=min(rnk(L),rnk(R))
  gain+=b-j
  checks+=1
print('exact affine fiber and private nonlinear count controls',checks,'total eliminated shared bits',gain)
# A real transformed universal-count CNF: fresh sigma bits are linearly
# scrambled; actual row parser sees (q,u), column equality sees (q,v).
# Row-only and col-only auxiliaries forced; k unused kernel bits add exact
# multiplicity and require paying the corresponding modulus precision.
T=5;m=1;r=2;c=2;k=1;b=m+r+c+k
rows=[1<<i for i in range(b)]
for _ in range(14):
 i,j=rng.sample(range(b),2);rows[i]^=rows[j]
assert rnk(rows)==b
L=rows[:m+r];R=rows[:m]+rows[m+r:m+r+c]
base,raw0,valid0,out0=parser(T,m)
nF=3*T;nI=nF+m+b+6
cc=Circuit(nI)
sig=list(range(nF+m,nF+m+b));xx=list(range(nF+m+b,nI-3));yy=list(range(nI-3,nI))
def affine_wire(mask):
 ins=[sig[i] for i in range(b) if (mask>>i)&1]
 if not ins:return cc.gate((),lambda:False)
 o=ins[0]
 for a in ins[1:]:o=cc.gate((o,a),lambda x,y:x^y)
 return o
qv=[affine_wire(a) for a in rows[:m]]
uv=[affine_wire(a) for a in rows[m:m+r]]
vv=[affine_wire(a) for a in rows[m+r:m+r+c]]
# Copy every actual parser gate with witness input replaced by affine q.
ix=list(range(nF))+qv+xx+yy
for ins,fn in base.g:ix.append(cc.gate(tuple(ix[i] for i in ins),fn))
g0=ix[out0]
checksL=[cc.gate((uv[i],i%nF),lambda a,b:a==b) for i in range(r)]
checksR=[cc.gate((qv[i],nF+i),lambda a,b:a==b) for i in range(m)]
checksR += [cc.gate((vv[i],nF+i%m),lambda a,b:a==b) for i in range(c)]
g=cc.and_(g0,*checksL,*checksR);raw=cc.emit(g)
# Gate-level normalization certificate: recompute every explicitly introduced
# affine wire's linear mask by symbolic XOR before any nonlinear parser gates.
aff={sig[i]:1<<i for i in range(b)}
for o in range(nI,min(ix[base.n:] or [len(cc.g)+nI])):
 ins,fn=cc.g[o-nI]
 if not ins:aff[o]=0
 else:
  assert tuple(int(fn(x,y)) for x,y in ((0,0),(0,1),(1,0),(1,1)))==(0,1,1,0)
  aff[o]=aff[ins[0]]^aff[ins[1]]
assert [aff[o] for o in qv+uv+vv]==rows[:m+r+c]
cores=[tuple(N.encode_formula((((0,1),),))),tuple(N.encode_formula((((0,0),),)))]
cases=rawchecks=0;chosen=None
for F in cores:
 for w in itertools.product((0,1),repeat=m):
  t=int(Q.val(Q.mark(F),Q.mark(w)))
  def U(l):
   q=l[:m];u=l[m:]
   return (2+2*int(Q.val(Q.mark(F),Q.mark(q)))) if u==tuple(F[i%nF] for i in range(r)) else 0
  def V(rr):
   return int(rr[:m]==w and rr[m:]==tuple(w[i%m] for i in range(c)))
  cnt,j,k0=factor(L,R,b,U,V)
  assert j==m and k0==k and cnt==(1<<k)*(2+2*t)
  # Exact entire physically generated CNF gate evaluations, including
  # each affine coordinate and every parser/count gate.
  got=0;valid=[];invalid=[]
  for s in range(1<<b):
   for x in range(8):
    a=cc.assignment(F+w+bits(b,s)+bits(3,x)+bits(3,0))
    if a[g]:got+=1;valid.append(a)
    elif not invalid:invalid.append(a)
  assert got==cnt
  for a in valid[:1]+invalid[:1]:
   assert N.raw_verify(raw,a)==bool(a[g]);rawchecks+=1
  chosen=valid[0];cases+=1
print('actual affine-normalized universal Val counts',cases,'actual raw checks',rawchecks,'separator bits',b,'shared',m,'kernel',k,'gates',len(cc.g),'raw bits',len(raw))
# Count baseline scales; original mod4 loses the distinction when k=1,
# corrected full precision remains exact without dividing by a nonunit.
assert all(((1<<k)*(2+2*t)-2**(k+1))%2**(k+2)!=0 if t else
           ((1<<k)*(2+2*t)-2**(k+1))%2**(k+2)==0 for t in (0,1))
# One actual historical full packet, not a run of hypothetical W.
rs=[N.Row(1,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in itertools.product(range(3),repeat=5)]
E=N.serialize(rs,1,5);parsed=N.parse(E,5);M=N.Machine(raw,5,1,lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
hist=[Q.P.snap(M)];M.step();hist.append(Q.P.snap(M))
rec=Q.P.build(E,raw,hist,1,chosen)
z=Q.packet(rec)
assert Q.qcheck(E,Q.mark((1,)),Q.mark(raw),bytearray(),z,parsed)
print('actual full old Q affine-normalized count packet',len(z),'bits','elapsed',M.t)
# Per-row small affine overlap is NOT global width: actual dynamic parity
# row selector a·sigma, R=id, column forces sigma=w. Over any odd prime
# the parity-even matrix is invertible (Walsh rank-one update).
def modrank(A,p):
 A=[[z%p for z in r] for r in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];q=pow(A[i][j],-1,p)
  A[i]=[(x*q)%p for x in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    q=A[k][j];A[k]=[(a-q*b)%p for a,b in zip(A[k],A[i])]
  i+=1
 return i
rawchecks=0;rankchecks=0
for n in range(1,6):
 A=[[int(parity(a,w)==0) for w in range(1<<n)] for a in range(1<<n)]
 for p0 in (3,5,7):
  assert modrank(A,p0)==1<<n
  rankchecks+=1
 if n>3:continue
 c=Circuit(2*n)
 terms=[c.gate((i,n+i),lambda a,b:a&b) for i in range(n)]
 o=terms[0]
 for x in terms[1:]:o=c.gate((o,x),lambda x,y:x^y)
 o=c.gate((o,),lambda x:1-x)
 rawpar=c.emit(o)
 for a in range(1<<n):
  for w in range(1<<n):
   W=c.assignment(bits(n,a)+bits(n,w))
   assert int(N.raw_verify(rawpar,W))==A[a][w]
   rawchecks+=1
print('row-dependent affine one-bit overlap rank counterchecks',rankchecks,'actual raw parity checks',rawchecks)
