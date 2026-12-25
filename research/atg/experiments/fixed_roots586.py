import random,itertools
R=random.Random(586)
def first(L,mask,n):
 if L<1 or any(k<0 or k>=L for k in mask) or mask.get(L-1,1)!=1:return []
 ones={k for k,b in mask.items() if b}|{L-1}
 f=L-len(set(mask)|{L-1})
 cap=n if f>=(n-1).bit_length() else min(n,1<<f)
 low=[]
 k=0
 while len(low)<(cap-1).bit_length():
  if k not in mask and k!=L-1:low.append(k)
  k+=1
 return [frozenset(ones|{v for i,v in enumerate(low) if x>>i&1}) for x in range(cap)]
def match(dom):
 right={}
 def dfs(i,seen):
  for v in dom[i]:
   if v in seen:continue
   seen.add(v)
   if v not in right or dfs(right[v],seen):right[v]=i;return True
  return False
 for i in range(len(dom)):
  if not dfs(i,set()):
   S={i};V=set();old=-1
   while old!=len(S):
    old=len(S);V={v for j in S for v in dom[j]}
    S|={right[v] for v in V if v in right}
   assert len(V)<len(S)
   return None,S,V
 return {i:v for v,i in right.items()},None,None
def full(L,mask):
 return [frozenset(k for k in range(L) if x>>k&1) for x in range(1<<(L-1),1<<L) if all((x>>k&1)==b for k,b in mask.items())]
def number(w):return sum(1<<k for k in w)
cases=sat=bad=prefix=colors=0
for _ in range(600):
 L=R.randrange(1,8);n=R.randrange(1,10)
 masks=[{k:R.randrange(2) for k in range(L) if R.random()<.35} for _ in range(n)]
 a=[first(L,m,n) for m in masks];b=[full(L,m) for m in masks]
 for x,y in zip(a,b):assert x==y[:n]
 x,S,V=match(a);y,_,_=match(b);assert (x is None)==(y is None)
 if x is None:
  assert V=={v for i in S for v in b[i]} and len(V)<len(S);bad+=1
 else:
  assert len(set(x.values()))==n and all(v in b[i] for i,v in x.items());sat+=1
 cases+=1
for _ in range(200):
 n=R.randrange(1,9);p=R.randrange(1,5);L=[p+R.randrange(6) for i in range(n)]
 masks=[{k:R.randrange(2) for k in range(l) if R.random()<.25} for l in L]
 if any(m.get(l-1,1)!=1 for m,l in zip(masks,L)):continue
 proj=[{k-(l-p):v for k,v in m.items() if k>=l-p} for m,l in zip(masks,L)]
 x,_,_=match([first(p,m,n) for m in proj])
 if x is None:continue
 roots=[(number(x[i])<<(l-p))|sum(v<<k for k,v in masks[i].items() if k<l-p) for i,l in enumerate(L)]
 assert all(r.bit_length()==l and all(r>>k&1==v for k,v in m.items()) for r,l,m in zip(roots,L,masks))
 for i,j in itertools.combinations(range(n),2):
  for du,dv in itertools.product(range(4),repeat=2):
   u=(roots[i]<<du)|R.randrange(1<<du);v=(roots[j]<<dv)|R.randrange(1<<dv)
   assert u!=v;prefix+=1
for n in range(1,6):
 es=list(itertools.combinations(range(n),2))
 for _ in range(30):
  E=[e for e in es if R.random()<.6]
  c=any(all(a[i]!=a[j] for i,j in E) for a in itertools.product(range(3),repeat=n))
  s=any(all(x!=7 for x in a) and all(a[i]!=a[j] for i,j in E) for a in itertools.product(range(4,8),repeat=n))
  assert c==s;colors+=1
huge=first(10**30,{0:1,1:0,8:1},9)
assert len(huge)==9 and all(10**30-1 in w and 0 in w and 1 not in w and 8 in w for w in huge)
print('PI216 fixed root controls',cases,'matching cases',sat,'SAT',bad,'Hall obstructions',prefix,'append comparisons',colors,'coloring reductions; symbolic huge length passed')
