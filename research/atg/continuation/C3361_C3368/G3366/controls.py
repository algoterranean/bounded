"""Native toy permutation bit-queries and exact scaled-density prefix controls.
The permutation is tiny and not alleged cryptographically hard."""
import importlib.util,sys,itertools,random
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('packed_q3366',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
seeds=list(itertools.product(range(2),repeat=3))
def perm(x):return (x[2]^1,x[0],x[1]^1)
def inv(z):return (z[1],z[2]^1,z[0]^1)
def formula(z,i,pads):
 x=inv(z)
 return N.encode_formula([[(j,bool(b))] for j,b in enumerate(x)]+[[(i,True)]]+[[ (0,True),(0,False) ]]*pads)
def code(kind):
 dest={'yes':1,'no':2,'timeout':0}[kind]
 return N.serialize([N.Row(dest,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
codes={k:code(k) for k in ['yes','no','timeout']}
parsed={k:N.parse(e,5) for k,e in codes.items()}
rawchecks=qchecks=badchecks=timely=late=0
for x in seeds:
 z=perm(x)
 for i in range(3):
  for pads in [0,2]:
   F=formula(z,i,pads)
   assert len(F)>=24*pads
   for y in seeds:
    assert N.raw_verify(F,y)==(y==x and x[i]==1)
    rawchecks+=1
   for k,E in codes.items():
    q,table=parsed[k]
    M=N.Machine(F,5,q,lambda z,a,w:table[N.scan_index(z,a,w)])
    rows=[Q.snap(M)]
    cap=len(F)+2
    while M.s<q and M.t<cap:
     M.step();rows.append(Q.snap(M))
    if k=='timeout':
     assert M.s<q and M.t==cap
     late+=1;badchecks+=1
     continue
    timely+=1
    ok=(k=='yes')==bool(x[i])
    for y in seeds:
     R=Q.build(E,F,rows,1,y)
     for a in seeds:
      passed=Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(a),R,parsed[k])
      expected=((y==x and x[i]==1) if k=='yes' else not(a==x and x[i]==1))
      assert passed==expected
      qchecks+=1
    # wrong sign has an actual witness to failure of the forall-challenge clause.
    if not ok:
     if k=='no':
      assert N.raw_verify(F,x)
     else:
      assert all(not N.raw_verify(F,y) for y in seeds)
     badchecks+=1
print('native permutation-bit',rawchecks,'Val',qchecks,'Q',timely,'timely runs',late,'timeouts',badchecks,'bad signed queries')
# Scaled density P(prefix)=2^depth * successful leaves. At leaves 0 or 2^m.
rng=random.Random(3366)
trees=edges=0
for m in range(4,11):
 n=1<<m;delta=max(1,n//(8*m))
 for trial in range(24):
  bad={i for i in range(n) if rng.randrange(4)!=0}
  if 4*len(bad)<3*n:continue
  prefix=0;score=len(bad)
  start=score
  for d in range(1,m+1):
   def density(p):
    span=1<<(m-d)
    return (1<<d)*sum(i in bad for i in range(p*span,(p+1)*span))
   l,r=density(2*prefix),density(2*prefix+1)
   assert l+r==2*score
   le=max(0,l+rng.randint(-delta,delta));re=max(0,r+rng.randint(-delta,delta))
   if le>=re:prefix=2*prefix;new=l
   else:prefix=2*prefix+1;new=r
   assert score<=new+2*delta
   score=new;edges+=1
  assert start>2*m*delta and score>0 and prefix in bad
  trees+=1
print('density controls',trees,'trees',edges,'greedy edges')
