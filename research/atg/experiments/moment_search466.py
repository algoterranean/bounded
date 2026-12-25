"""Finite R454/G455 combination: exact feature-rank pivot search."""
import itertools,random
rng=random.Random(466)
def span(xs):
 S={0}
 for x in xs:S|={x^s for s in S}
 return frozenset(S)
def feature(v,M,b):
 out=0;idx=0
 for d in range(b+1):
  for I in itertools.combinations(range(M),d):
   if all(v>>i&1 for i in I):out|=1<<idx
   idx+=1
 return out
def rank_basis(pairs):
 piv={};ans=[]
 for x,data in pairs:
  v=x
  while v:
   i=v.bit_length()-1
   if i not in piv:piv[i]=v;ans.append(data);break
   v^=piv[i]
 return ans
def wide(path,L,h,w):
 for active in path:
  a=[j for j in active if h[j] not in L]
  if len(a)>w:return a[:w+1]
 return None
def samples(paths,L,h,w,b,M):
 A=[]
 for v,tr,good in paths:
  pivot=wide(tr,L,h,w)
  if good or pivot:
   A.append((feature(v,M,b),(v,tr,good,pivot)))
 return rank_basis(A)
def sats(paths,h,w,b,M,s,k):
 visited=set();nodes=0
 def visit(L):
  nonlocal nodes
  if L in visited:return False
  visited.add(L);nodes+=1
  A=samples(paths,L,h,w,b,M)
  if len(A)<=k:return True
  if len(L)>=2**s:return False
  branches={h[j] for _,_,_,pivot in A[:k+1] if pivot for j in pivot}
  return any(visit(span(list(L)+[u])) for u in sorted(branches))
 return visit(frozenset({0})),nodes
checks=0;nodes=0;successes=0;strict=0
for trial in range(500):
 H=3;M=5;b=rng.choice((1,2,3));w=rng.choice((0,1,2));s=rng.choice((0,1,2));k=rng.randrange(1,7)
 h=[rng.randrange(1<<H) for _ in range(M)]
 a=rng.randrange(1<<M);paths=[]
 for _ in range(rng.randrange(3,16)):
  seed=rng.randrange(1<<H);v=a^sum(((seed&h[j]).bit_count()%2)<<j for j in range(M))
  # exact first-to-last event intervals on a finite spatial sequence,
  # each appears at least once and can contain intervening literal events.
  intervals=[]
  for j in range(M):
   l=rng.randrange(5);r=rng.randrange(l,7);intervals.append((l,r))
  tr=[{j for j,(l,r) in enumerate(intervals) if l<=u<=r} for u in range(7)]
  good=rng.randrange(3)==0
  paths.append((v,tr,good))
 spaces={span(xs) for r in range(s+1) for xs in itertools.combinations(range(1<<H),r)}
 expected=any(len(samples(paths,L,h,w,b,M))<=k for L in spaces)
 got,n=sats(paths,h,w,b,M,s,k)
 assert got==expected
 for L in spaces:
  for Q in spaces:
   if L<=Q:assert len(samples(paths,Q,h,w,b,M))<=len(samples(paths,L,h,w,b,M))
 checks+=1;nodes+=n;successes+=got
 if got and not any(all(len([j for j in act if h[j] not in L])<=w for _,tr,_ in paths for act in tr) for L in spaces):strict+=1
print('PI201 exhaustive actual-event-shaped moment exception cases',checks,'branch nodes',nodes,'successes',successes,'successes without full-width cover',strict)
