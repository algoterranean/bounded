from refuter import *
import random
rng=random.Random(2625)
q=0; b=0; scaled=0
for n in range(2,7):
 for g in range(2,4):
  for _ in range(60):
   vertices=list(range(n));rng.shuffle(vertices)
   c=frozenset(vertices[:rng.randint(0,min(2,n))])
   r=rng.randint(1,3); petals=[set() for _ in range(r)]
   for v in vertices:
    if v not in c:petals[rng.randrange(r)].add(v)
   cases=[(c,tuple(map(frozenset,petals))),(c,None)]
   p=[rng.randrange(-1,g) for i in vertices]
   for evt in cases:
    expected=0
    unknown=[i for i in range(n) if p[i]<0]
    for xs in product(range(g),repeat=len(unknown)):
     full=p.copy()
     for i,x in zip(unknown,xs):full[i]=x
     expected+=bad_event(evt,full)
    actual=event_weight(evt,p,g); assert expected==actual
    q+=1
    if unknown:
     weights=[]
     for x in range(g):
      z=p.copy();z[unknown[0]]=x
      weights.append(event_weight(evt,z,g))
     assert sum(weights)==actual
     U=len(evt[0])+sum(map(len,evt[1])) if evt[1] is not None else len(evt[0])
     orig=event_weight(evt,p,g,U)
     scaled_weights=[]
     for x in range(g):
      z=p.copy();z[unknown[0]]=x
      scaled_weights.append(event_weight(evt,z,g,U))
     assert sum(scaled_weights)==g*orig
     scaled+=1; b+=1
print("exact partial weights",q,"branch identities",b,"fixed-scale identities",scaled)
# sunflower extraction over all subfamilies on a small universe.
sets=[frozenset(a) for j in range(3) for a in combinations(range(4),j)]
sf=0
for mask in range(1<<len(sets)):
 f=[sets[i] for i in range(len(sets)) if (mask>>i)&1]
 if len(f)>max_family(2,2):
  c,petals=find_sunflower(f,2,2);assert len(petals)==2 and all(x in f for x in petals)
  assert petals[0]&petals[1]==c; sf+=1
print("sunflower instances",sf)
# Test whole DAG one-sided inequalities on all colors/positive cliques for
# hundreds of real shared-gate circuits at intentionally small parameters.
local=0; cg=0; refs=0; yes=0; no=0; compressed=0; truncated=0
n=8; k=4; l=2; r=2
for t in range(45):
 C=[("edge",i,j) for i,j in combinations(range(n),2)]
 C += [("const",0),("const",1)]
 # force compressor by building OR of disjoint edges and all edge list
 root=0
 for i in range(1,28):
  C.append(("or",root,i));root=len(C)-1
 for _ in range(20): C.append((rng.choice(("and","or")),rng.randrange(len(C)),rng.randrange(len(C))))
 F,pos,neg=approx(C,l,r)
 compressed+=len(neg);truncated+=len(pos)
 for K0 in combinations(range(n),k):
  K=frozenset(K0)
  if all(not a<=K for a in pos):
   assert not run_circuit(C,lambda i,j:i in K and j in K) or any(a<=K for a in F[-1])
  local+=1
 for col in product(range(k-1),repeat=n):
  if all(not bad_event(e,col) for e in neg):
   assert not any(rainbow(a,col) for a in F[-1]) or run_circuit(C,lambda i,j:col[i]!=col[j])
  cg+=1
 ans=refute(C,n,k,l,r)
 if ans:
  assert check_certificate(C,n,k,ans)
  refs+=1;yes+=ans[0]=="YES";no+=ans[0]=="NO"
# Explicit simple certified branch fixtures.
x=refute([("const",0)],8,4,2,2); assert x and x[0]=="YES" and check_certificate([("const",0)],8,4,x);yes+=1
x=refute([("edge",0,1)],8,4,2,2); assert x and x[0]=="NO" and check_certificate([("edge",0,1)],8,4,x);no+=1
# Genuine compressed final DAG example: OR of 2 disjoint edges is not enough
# to force sunflower with width2/r2 cap; 6 edges all pairwise disjoint suffice.
C=[("edge",2*i,2*i+1) for i in range(6)]
root=0
for i in range(1,6):C.append(("or",root,i));root=len(C)-1
x=refute(C,33,33,2,2);assert x and x[0]=="NO" and x[3]>0 and check_certificate(C,33,33,x);no+=1
print("DAG positive checks",local,"DAG color checks",cg,"compressed replacements",compressed,
      "truncation events",truncated,"certified random refuters",refs,"YES",yes,"NO",no)
print("PASS")
