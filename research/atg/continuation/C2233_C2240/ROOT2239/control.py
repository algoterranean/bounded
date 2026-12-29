from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Q
import runpy,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2209_C2216/Z2211'))
# Execute verified historical implementations, avoid earlier test suites.
D={'__file__':str(cont/'C2225_C2232/A2229/check.py')}
exec(Path(D['__file__']).read_text().split('for m in (2,4,8):')[0],D)
C=__import__('closure')
def pack(E):return E.F,E.w,E.c
def get(E):return C.Evidence(*E)
def pos(c):return C.Evidence(C.enc((((0,c),),)),w=C.mark((c,)))
def anc(A):return C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
def false():return C.Evidence(C.enc(((),)),c=C.cert(C.record(C.FALSE)))
def e0(A,b):return pack(C.jE(anc(A)) if b else C.andE(anc(A),pos(1)))
def e1(E,b):return pack(C.orE(get(E),false()) if b else C.jE(get(E)))
def e2(E,b):return pack(C.orE(pos(1),get(E)) if b else C.andE(get(E),pos(0)))
def legal(A,E):
 f,w,c=E
 return bool(C.Q.val(f,w)) if w is not None else C.verify(A,f,c)
def bag0(R,a):
 A=D['build'](R);return A,e0(A,a)
def bag1(R,a,b):
 A=D['build'](R);E=e0(A,a);return E,e1(E,b)
def bag2(R,a,b,c):
 A=D['build'](R);E=e1(e0(A,a),b);return E,e2(E,c)
checks=0
for R in product((0,1),repeat=4):
 root=[bag0(R,a) for a in (0,1)]
 mid=[bag1(R,a,b) for a,b in product((0,1),repeat=2)]
 last=[bag2(R,a,b,c) for a,b,c in product((0,1),repeat=3)]
 A=root[0][0];assert all(A==z[0] for z in root)
 assert Counter(z[1] for z in root)==Counter({x:k//2 for x,k in Counter(z[0] for z in mid).items()})
 assert Counter(z[1] for z in mid)==Counter({x:k//2 for x,k in Counter(z[0] for z in last).items()})
 for _,E0 in root:
  assert legal(A,E0)
  for E0_,E1 in mid:
   if E0_!=E0:continue
   assert legal(A,E1)
   for E1_,E2 in last:
    if E1_!=E1:continue
    assert legal(A,E2)
    w=D['extract'](A,D['prefix'](R)[1],0);assert D['Q'].val(A,w)
    checks+=1
print('actual coherent puzzle-anchor prefixes',checks)
# Independent bounded trials with exact rational first-hit conditional laws.
for T in (1,2,3,4):
 for p in (Q(1,2),Q(1,4),Q(3,4)):
  # Conditional successful matching output has two equal subtypes.
  first=[sum((1-p)**j*p/2 for j in range(T))]*2
  fail=(1-p)**T
  assert sum(first)+fail==1 and first[0]==first[1]
  # two conditional kernels, failure TV to ideal law
  totalFail=1-(1-fail)**2
  assert totalFail<=2*fail
print('first-hit law and hybrid error checks',12)
# Explicit rare-separator case: entropy can remain logarithmic even with
# exponentially many support elements; a small tail is paid, not asserted absent.
for n in (4,8,16):
 tail=Q(1,n);N=2**n
 assert tail*n==1
 # heavy symbol probability 1-tail, each tail symbol mass tail/N
 assert tail/N<Q(1,(n+2)**2)
print('rare, exponentially large conditional support controls',3)
# Approximate local overlap: parent Bernoulli 1/2, child 3/4,
# grandchild 5/8 on shared actual evidence coordinate. For each R,
# independent child rejection distributions are sampled from these weights.
def tv(p,q):
 return sum(abs(p.get(x,Q(0))-q.get(x,Q(0))) for x in p.keys()|q.keys())/2
for R in product((0,1),repeat=4):
 A=D['build'](R)
 p0={0:Q(1,2),1:Q(1,2)}
 p1={0:Q(1,4),1:Q(3,4)}
 p2={0:Q(3,8),1:Q(5,8)}
 s0={b:v for b,v in p0.items()}
 fail=Q(0);T=12
 for depth,target in enumerate((p1,p2),1):
  nxt={}
  for b,mass in s0.items():
   if b=='FAIL':nxt[b]=nxt.get(b,Q(0))+mass;continue
   prob=target[b]
   noc=(1-prob)**T
   nxt[b]=nxt.get(b,Q(0))+mass*(1-noc)
   nxt['FAIL']=nxt.get('FAIL',Q(0))+mass*noc
   E=e0(A,b); assert legal(A,E)
  beta=sum(v*(1-v)**T for v in target.values())
  eta=tv(p0,p1) if depth==1 else tv(p1,p2)
  assert tv(nxt,target)<=tv(s0,p0 if depth==1 else p1)+eta+beta
  assert nxt['FAIL']<=tv(nxt,target)
  s0=nxt
print('approximate shared-marginal failure controls',32)
