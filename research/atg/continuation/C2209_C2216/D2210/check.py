"""Exact finite separator contraction on actual historical Q records and
raw Val. Full hypothetical R1436 W is not instantiated in these tests."""
from pathlib import Path
from fractions import Fraction
import itertools,random,math
P=Path(__file__).resolve().parents[2]
# Use actual historical raw grammar/witness checker and serializer.
p=P/'C2193_C2200/L2198/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('cases=entries=guardchecks=0')[0],env)
Q,raw,words,rank,normalize=(env[k] for k in ('Q','raw','words','rank','normalize'))
N=Q.P.N
rng=random.Random(2210)
scans=list(itertools.product(range(4),itertools.product(range(3),repeat=5)))
E=N.serialize([N.Row(1,tuple(w)+(1,)+(1,)*5) for _,w in scans],1,5)
parsed=N.parse(E,5);assert parsed is not None
u=Q.mark((1,))
def raw_cnf(clauses):return bytes(raw.encode(tuple(tuple(c) for c in clauses)))
def packet(F,w):
 rF=Q.unmark(F)
 M=N.Machine(rF,5,1,lambda s,ac,wc:parsed[1][N.scan_index(s,ac,wc)])
 H=[Q.P.snap(M)];M.step();H.append(Q.P.snap(M))
 return Q.packet(Q.P.build(E,rF,H,1,Q.unmark(w)))
# A concrete proof-certificate graph partition: separator is the full
# candidate marked witness, row private block the actual finite short
# accepted packet catalog with that assignment, col block equality to
# supplied w. No pretend compact separator. Every valid pair has genuine Q.
records=entries=bits=0
for m in (2,3,4):
 S=words(m);assign=[raw.mark(s) for s in S]
 forms=[]
 # All unit assignments exercise the actual old raw satisfaction checker.
 for s in S:forms.append(raw_cnf([((i,b),) for i,b in enumerate(s)]))
 # Genuine width-3 (or 2 on m=2) clauses with dense names, extra tautologies.
 for _ in range(5):
  clauses=[tuple((i,rng.randrange(2)) for i in rng.sample(range(m),min(3,m))) for _ in range(3)]
  clauses.extend((((i,0),(i,1)) for i in range(m)))
  forms.append(raw_cnf(clauses))
 forms=list(dict.fromkeys(forms))
 mat=[];U=[]
 for F in forms:
  ps=[]
  for w in assign:
   if Q.val(F,w):
    z=packet(F,w);assert Q.qcheck(E,u,F,w,z,parsed);ps.append(z);records+=1;bits+=len(z)
  row=[]
  for s in assign:
   # Count actual native accepted records of this row with exactly
   # the separator assignment; every catalog entry physically validated.
   hit=0
   for z in ps:
    rec=Q.decode(E,F,u,z,parsed)
    hit+=int(rec is not None and tuple(rec.assignment)==tuple(s) and Q.qcheck(E,u,F,s,z,parsed))
   row.append(hit)
  U.append(row)
  V=[int(Q.val(F,w)) for w in assign];mat.append(V)
  assert row==V
  entries+=len(assign)
 # Exact graph factorization: integer counts, then mod p^s; col block
 # diagonal equality factor. Includes arbitrary non-unit actual raw clauses.
 for p0,s0 in ((2,1),(2,4),(3,2)):
  mod=p0**s0
  assert [[sum(U[i][k]*int(assign[k]==assign[j]) for k in range(len(S)))%mod
     for j in range(len(S))] for i in range(len(U))]==mat
 assert rank(mat)==len(S)
print('genuine Q separator packet counts',records,'cross support entries',entries,'full bits',bits)
# Independent general finite graph separator algebra with nonlinear
# private constraints; compare exhaustive count to factor contraction.
cases=0
for b in range(1,4):
 S=words(b);X=words(3);Y=words(3)
 for _ in range(8):
  l=[[(rng.randrange(2),rng.randrange(2)) for x in X] for s in S]
  r=[[(rng.randrange(2),rng.randrange(2)) for y in Y] for s in S]
  # each private assignment passes its two local checks
  left=lambda s,x:all(l[s][x]);right=lambda s,y:all(r[s][y])
  a=sum(left(i,j)*right(i,k) for i in range(len(S)) for j in range(len(X)) for k in range(len(Y)))
  c=sum(sum(left(i,j) for j in range(len(X)))*sum(right(i,k) for k in range(len(Y))) for i in range(len(S)))
  assert a==c
  for mod in (2,4,9,17):
   assert sum((sum(left(i,j) for j in range(len(X)))%mod)*(sum(right(i,k) for k in range(len(Y)))%mod) for i in range(len(S)))%mod==a%mod
  cases+=1
print('nonlinear private graph contraction controls',cases)
# Large modulus and coprime precision support (count may be even or
# divisible by several primes; all are finite arithmetic checks).
mods=[2,3,5,7,11];M=math.prod(mods)
for count in range(M):
 assert (count>0)==any(count%m!=0 for m in mods)
print('coprime support counts',M)
