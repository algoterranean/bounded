import random,itertools
def rankbasis(xs):
 B={}
 for x in xs:
  z=x
  while z:
   k=z.bit_length()-1
   if k not in B:B[k]=z;break
   z^=B[k]
 return B
def span(xs):
 out={0}
 for x in xs:out|={u^x for u in out}
 return frozenset(out)
def feature(v,M,b):
 x=0;q=0
 for k in range(b+1):
  for I in itertools.combinations(range(M),k):
   if all(v>>j&1 for j in I):x|=1<<q
   q+=1
 return x
def path(v,events,reads,idx):
 # Event literal with signs, clause close; actual append indices exactly once.
 q=0;good=True;seen=[];sites={}
 for t,e in enumerate(events):
  if e[0]=='close':good &= bool(q);q=0;continue
  j=e[1];sites.setdefault(j,[]).append(t)
  if e[0]=='lit':q |= ((v>>j)&1)^e[2]
  else:assert e[0]=='app';seen.append(j)
 assert sorted(seen)==list(range(len(seen)))
 first={};C=set()
 for i,z in reads:
  if i not in first:first[i]=z
  elif first[i]!=z:C.add(i)
 active=[{j for j,ts in sites.items() if ts[0]<=t<=ts[-1]} for t in range(len(events))]
 return (v,active,good,frozenset(C),idx)
def basis_paths(rows,h,I,L,w,M,b):
 B={};out=[]
 for v,active,good,C,idx in rows:
  if C&I or (not good and all(sum(h[j] not in L for j in act)<=w for act in active)):continue
  z=feature(v,M,b)
  while z:
   k=z.bit_length()-1
   if k not in B:B[k]=z;out.append((v,active,good,C,idx));break
   z^=B[k]
 return out
def search(rows,h,r,s,w,k,M,b):
 nodes=0
 def go(I,L):
  nonlocal nodes
  nodes+=1
  B=basis_paths(rows,h,I,L,w,M,b)
  if len(B)<=k:return (I,L)
  X=set();F=set()
  for v,active,good,C,idx in B[:k+1]:
   X|=C
   piv=next((tuple(j for j in sorted(act) if h[j] not in L) for act in active if sum(h[j] not in L for j in act)>w),())
   F|={h[j] for j in piv[:w+1]}
  if len(I)<r:
   for x in sorted(X-I):
    z=go(I|{x},L)
    if z is not None:return z
  if len(L).bit_length()-1<s:
   for f in sorted(F):
    assert f not in L
    z=go(I,L|{u^f for u in L})
    if z is not None:return z
  return None
 return go(frozenset(),frozenset({0})),nodes
M=3;h=[1,2,4];b=2
base=path(0,[('app',j) for j in range(M)],[],0)
# Coherent nonverifying wide: literals before app for overlapping names 0,1.
wide=path(1,[('lit',0,1),('lit',1,0),('close',),('app',0),('app',1),('app',2)],[],1)
# Incoherent but verified narrow: retained unless pin at 0.
bad=path(2,[('app',j) for j in range(M)],[(0,0),(1,1),(0,1)],2)
rows=[base,wide,bad]
assert search(rows,h,1,1,1,1,M,b)[0] is not None
assert search(rows,h,0,1,1,1,M,b)[0] is None
assert search(rows,h,1,0,1,1,M,b)[0] is None
rng=random.Random(474);cases=nodes=success=joint=0
for t in range(400):
 M=4;H=3;h=[rng.randrange(1<<H) for j in range(M)]
 # All vectors in fixed conservative actual affine chart by common seed.
 a=rng.randrange(1<<M);rows=[]
 for i in range(rng.randrange(3,15)):
  seed=rng.randrange(1<<H);v=a
  for j,f in enumerate(h):v^=((f&seed).bit_count()&1)<<j
  events=[]
  for _ in range(rng.randrange(4)):
   for __ in range(rng.randrange(1,4)):events.append(('lit',rng.randrange(M),rng.randrange(2)))
   events.append(('close',))
  # Insert all unique append labels in arbitrary positions while preserving literal parse order.
  for j in range(M):events.insert(rng.randrange(len(events)+1),('app',j))
  reads=[(x,rng.randrange(2)) for x in range(4)]
  reads += [(rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))]
  rows.append(path(v,events,reads,i))
 r=rng.randrange(3);s=rng.randrange(3);w=rng.randrange(3);k=rng.randrange(1,5);b=rng.randrange(1,3)
 spaces={span(xs) for z in range(s+1) for xs in itertools.combinations(range(1<<H),z)}
 pins=[frozenset(x) for z in range(r+1) for x in itertools.combinations(range(4),z)]
 expected=any(len(basis_paths(rows,h,I,L,w,M,b))<=k for I in pins for L in spaces)
 got,n=search(rows,h,r,s,w,k,M,b)
 assert (got is not None)==expected
 if got is not None:
  I,L=got;assert len(I)<=r and len(L).bit_length()-1<=s
  assert len(basis_paths(rows,h,I,L,w,M,b))<=k
  success+=1
  if search(rows,h,0,s,w,k,M,b)[0] is None and search(rows,h,r,0,w,k,M,b)[0] is None:joint+=1
 nodes+=n;cases+=1
print('PI202 joint conflict/moment finite controls',cases,'nodes',nodes,'successes',success,'strict joint random successes',joint,'explicit joint-only example passed')
