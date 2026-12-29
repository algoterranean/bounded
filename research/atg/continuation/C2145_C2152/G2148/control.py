"""Actual complete literal native table and replay; no host canonicalization
during execution. Independent quotient specification/witness checks."""
import canonical as C
import hashlib,itertools,random
E,q=C.compile_actual()
print('literal code SHA256',hashlib.sha256(E).hexdigest(),flush=True)
r=random.Random(2148)
cases=[(),((),),(((0,1),),),(((0,0),(0,1)),),(((3,1),(1,0)),((4,0),)),(((1,1),),((1,1),)),((),((1,1),)),(((0,1),(3,0)),((0,1),))]
for _ in range(38):
 cases.append(tuple(tuple((r.randrange(5),r.randrange(2)) for _ in range(r.randrange(5))) for _ in range(r.randrange(6))))
for rep in (2,4,8):
 cases.append(tuple([((1,1),(0,0),(1,1))]*rep+[((5,0),(5,1))]*rep+[((0,0),)]*rep))
steps=fw=bw=ib=ob=maxsteps=0
for i,cn in enumerate(cases):
 F=C.N.encode_formula(cn);K,t=C.run(E,q,F);expected,names=C.spec(cn)
 assert K==expected,(i,cn,K,expected)
 assert len(K)<=len(F)
 n0=1+max((v for c in cn for v,b in c),default=-1);n1=len(names)
 for w in itertools.product((0,1),repeat=n0):
  a=tuple(w[j] for j in names)
  assert C.N.raw_verify(F,w)==C.N.raw_verify(K,a)
  fw+=1
 for a in itertools.product((0,1),repeat=n1):
  if C.N.raw_verify(K,a):
   w=[0]*n0
   for j,b in zip(names,a):w[j]=b
   assert C.N.raw_verify(F,w);bw+=1
 steps+=t;ib+=len(F);ob+=len(K);maxsteps=max(maxsteps,t)
 assert t<=500*(len(F)+2)**3
print('native legal raw cases',len(cases),'input bits',ib,'output bits',ob,'actual transitions',steps,'max transitions',maxsteps,'projection',fw,'lifts',bw,flush=True)
# Explicit malformed raw grammar, finite checked guard branches.
bad=[(0,), (1,), C.tok(1),C.tok(0),C.tok(0)+C.tok(2)+C.tok(5)+C.tok(1),C.tok(0)+C.tok(6)+C.tok(1)]
for f in bad:
 k,t=C.run(E,q,f);assert k is None
 print('malformed length',len(f),'NO',t,flush=True)
