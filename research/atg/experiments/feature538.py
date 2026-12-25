import random,itertools,math
R=random.Random(538)
def subs(h,d):
 return [sum(1<<j for j in I) for s in range(1,d+1) for I in itertools.combinations(range(h),s)]
def phi(t,lib):return sum(int(t&x==x)<<j for j,x in enumerate(lib))
def unionlib(lib,b):
 U={0}
 for _ in range(b):U|={a|c for a in U for c in lib}
 return U
def feat(t,lib):return sum(int(t&x==x)<<j for j,x in enumerate(lib))
def rank(xs):
 B={}
 for z in xs:
  while z:
   k=z.bit_length()-1
   if k not in B:B[k]=z;break
   z^=B[k]
 return len(B)
cl=0
for h in range(1,7):
 for t in range(1<<h):
  for I in subs(h,h):
   for z in (0,1):
    direct=all((not z) or (t>>i&1) for i in range(h) if I>>i&1) and (z or any(not(t>>i&1) for i in range(h) if I>>i&1))
    assert bool(direct)==(z==int(t&I==I));cl+=1
cases=checks=stable=prefix=0
for i in range(210):
 h=R.randrange(2,8);d=R.randrange(1,min(h,3)+1);b=R.randrange(1,4)
 lib=subs(h,d)
 if i%2:lib=[x for x in lib if x.bit_count()==1 or R.randrange(2)]
 U=sorted(unionlib(lib,b));r=max(x.bit_count() for x in U)
 if not i%2:assert U==[x for x in range(1<<h) if x.bit_count()<=min(h,b*d)] and len(U)==sum(math.comb(h,j) for j in range(min(h,b*d)+1))
 K=1<<h
 assert rank(feat(t,U) for t in range(K))==len(U)
 f=R.randrange(K+1);E=set(R.sample(range(K),f));S=[t for t in range(K) if t not in E]
 rr=rank(feat(t,U) for t in S)
 assert rr>=max(0,len(U)-f)
 if f<1<<(h-r):assert rr==len(U);stable+=1
 if r==h and len(U)==K:assert rr==len(S)
 # For a selected subset of genuine abstract observations, assign arbitrary three bit prefixes.
 # Literal projection from their whole output feature vectors is realized by fixed chosen monomial blocks.
 witness={0:()}
 for _ in range(b):
  for a,I in list(witness.items()):
   if len(I)>=b:continue
   for j,x in enumerate(lib):
    if a|x not in witness:witness[a|x]=I+(j,)
 assert set(witness)==set(U)
 for t in S[:5]:
  out=phi(t,lib);a=R.randrange(8)
  joint=(a<<len(lib))|out
  got=sum(int(all(joint>>j&1 for j in witness[u]))<<q for q,u in enumerate(U))
  assert got==feat(t,U);prefix+=1
 cases+=1;checks+=len(S)
assert len(unionlib(subs(8,2),2))==163
print('PI210 feature graph controls',cl,'AND-clause checks',cases,'library cases',checks,'observed rows',stable,'full-rank erasure cases',prefix,'arbitrary prefix projections; h8 d2 b2 rank163')
