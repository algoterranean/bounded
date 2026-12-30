"""Physical short-section cut-view and dyadic half-ring controls.
The winning source W is hypothetical; actual records below are one-step diagnostics."""
from pathlib import Path
from fractions import Fraction as R
import itertools,random,math
P=Path(__file__).resolve().parents[2]
# Exact L2198 raw tag constructor and old Q, without executing prior checks.
p=P/'C2193_C2200/L2198/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('cases=entries=guardchecks=0')[0],env)
Q,raw,tag,words,rank,normalize=(env[k] for k in ('Q','raw','tag','words','rank','normalize'))
N=Q.P.N
scans=list(itertools.product(range(4),itertools.product(range(3),repeat=5)))
E=N.serialize([N.Row(1,tuple(w)+(1,)+(1,)*5) for _,w in scans],1,5)
parsed=N.parse(E,5);assert parsed is not None
u=Q.mark((1,))
rng=random.Random(2202)
def factorize(rows,cols,observe):
    # Each view may depend on row and past observations. Group only by
    # unordered key/value pairs, not chronological order or repetition.
    data=[[observe(s,t) for t in cols] for s in rows]
    patterns={frozenset(tr) for row in data for _,tr in row}
    compat=lambda t,p: all(t[k]==v for k,v in p)
    refs={p: next(t for t in cols if compat(t,p)) for p in patterns}
    F=[[observe(s,refs[p])[0] if frozenset(observe(s,refs[p])[1])==p else R(0)
       for p in patterns] for s in rows]
    B=[[int(compat(t,p)) for t in cols] for p in patterns]
    A=[[x for x,_ in row] for row in data]
    for i,s in enumerate(rows):
      for j,t in enumerate(cols):
        active=sum(frozenset(observe(s,refs[p])[1])==p and compat(t,p) for p in patterns)
        assert active==1
        assert A[i][j]==sum(F[i][k]*B[k][j] for k in range(len(patterns)))
    assert rank(A)<=len(patterns)
    return A,len(patterns),sum(len(tr) for row in data for _,tr in row)

def actual_observer(s,t):
    # Row-dependent address order and repeated read. Real t bits come from
    # decoded original marked assignment field, not expected tag metadata.
    n=len(s);unseen=set(range(n));tr=[];pos=sum(s)%n
    while unseen:
      j=min(unseen,key=lambda i:(i-pos)%n);unseen.remove(j)
      v=t[j];tr.append((j,v))
      if j%2==0:tr.append((j,v))
      if v!=s[j]:return R(0),tr
      pos=(j+1+v)%n
    return R(1,2),tr

packets=entries=bits=reads=widths=0
for core in [(),(((0,1),),)]:
 G=bytes(normalize(bytes(raw.encode(core)),count=False)[0])
 a=next(x for x in words(raw.width(raw.parse(G))) if Q.val(G,raw.mark(x)))
 for m in (2,3,4):
  S=words(m);F=[tag(G,s) for s in S];Z=[];W=[]
  for f,t in zip(F,S):
   rF=Q.unmark(f);w=raw.mark(a+t+(0,))
   M=N.Machine(rF,5,1,lambda s,ac,wc:parsed[1][N.scan_index(s,ac,wc)])
   H=[Q.P.snap(M)];M.step();H.append(Q.P.snap(M))
   z=Q.packet(Q.P.build(E,rF,H,1,Q.unmark(w)))
   assert Q.qcheck(E,u,f,w,z,parsed)
   rec=Q.decode(E,f,u,z,parsed)
   W.append(tuple(Q.unmark(rec.assignment)[len(a):len(a)+m]))
   Z.append(z);packets+=1;bits+=len(z)
  A,width,rr=factorize(S,W,actual_observer)
  widths+=width;reads+=rr
  for i,f in enumerate(F):
   for j,z in enumerate(Z):
    assert A[i][j]==R(int(Q.qcheck(E,u,f,raw.mark(a),z,parsed)),2)
    entries+=1
  assert rank(A)==len(S)
print('actual short Q/cut views',packets,'packets',entries,'crosses',bits,'bits',reads,'ordered reads',widths,'unordered patterns')

# Arbitrary row-dependent trees with repeat/branching, no actual source
# eligibility inferred. Pattern aggregation identity tested exactly.
cases=0
for M in (4,6,8):
 for trial in range(10):
  cols=[tuple(rng.randrange(3) for _ in range(M)) for _ in range(8)]
  rows=list(range(6))
  lim=1+trial%3
  def obs(s,t):
   tr=[];j=s%M;acc=s
   for k in range(lim+2):
    v=t[j];tr.append((j,v));acc=(acc+2*v+1)%11
    j=(j+v+s+k)%M if k<lim else j
   return R(acc-5,7),tr
  A,w,nr=factorize(rows,cols,obs)
  # k distinct observations may be fewer than steps.
  k=max(len({j for j,v in obs(s,t)[1]}) for s in rows for t in cols)
  assert w<=sum(math.comb(M,i)*3**i for i in range(k+1))
  cases+=1
print('adaptive unordered view factorization cases',cases)

# Nondeterministic view receipt must identify a tag: exact minimum probe
# count on full and residual half cubes, no enumeration claim for large m.
checks=0
for m in (4,5,6,7):
 for frac in (1,2):
  all_=words(m);S=all_ if frac==1 else rng.sample(all_,len(all_)//2)
  pats=set();ks=[]
  for s in S:
   found=None
   for k in range(m+1):
    for J in itertools.combinations(range(m),k):
     P0=frozenset((j,s[j]) for j in J)
     if sum(all(t[j]==v for j,v in P0) for t in S)==1:
      found=P0;break
    if found is not None:break
   assert found is not None and found not in pats
   pats.add(found);ks.append(len(found));checks+=1
  assert len(S)<=sum(math.comb(m,k)*2**k for k in range(max(ks)+1))
  if frac==1:assert min(ks)==m
print('nondeterministic unique tag certificate checks',checks)

# Arithmetic rule composition on exact half-bit residues: random AST
# circuits including repeated squaring, cancellation, arbitrary constants.
def ast(depth,mod):
 if not depth or rng.random()<.25:return rng.choice(['x','y',rng.randrange(-mod,mod)])
 return (rng.choice(['+','-','*']),ast(depth-1,mod),ast(depth-1,mod))
def ev(t,x,y,m):
 if t=='x':return x
 if t=='y':return y
 if isinstance(t,int):return t%m
 op,a,b=t;u,v=ev(a,x,y,m),ev(b,x,y,m)
 return {'+':u+v,'-':u-v,'*':u*v}[op]%m
def dist(z,m):
 r=z%m;return min(r,m-r)
rings=0
for s in range(2,11):
 mod=2**s;h=mod//2
 for trial in range(120):
  t=ast(5,mod);vals=[ev(t,a*h,b*h,mod) for a,b in ((0,0),(0,1),(1,0),(1,1))]
  assert (vals[3]-vals[2]-vals[1]+vals[0])%mod==0
  # Approximation of half-AND cannot reach GLN's error (even for N=1).
  err=max(dist(vals[j]-(h if j==3 else 0),mod) for j in range(4))
  assert 4*err>=h and err>mod/16
  rings+=1
 # With access to *unscaled* Boolean operands, the missing AND is possible.
 assert [h*a*b%mod for a,b in ((0,0),(0,1),(1,0),(1,1))]==[0,0,0,h]
print('dyadic exact/approximate half-Boolean ring AST controls',rings)
