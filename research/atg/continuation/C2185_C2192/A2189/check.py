from itertools import combinations,product
import random
def powerset(V):
 for k in range(len(V)+1):yield from map(set,combinations(V,k))
def hull(S,op):
 S=set(S)
 while True:
  U=S|{op[a][b] for a in S for b in S}
  if U==S:return S
  S=U
def maximal(n,op,base,anchor):
 candidates=[S for S in powerset(range(n)) if base<=S and not S&anchor and hull(S,op)==S]
 return [S for S in candidates if not any(S<T for T in candidates)]
def cover(M,W,op,anchor):
 if not W:return [],0
 W=tuple(sorted(W));terms={W:'w'}
 for c in sorted(M):terms[(c,)*len(W)]=str(c)
 while True:
  size=len(terms);old=list(terms.items())
  for u,tu in old:
   for v,tv in old:
    z=tuple(op[a][b] for a,b in zip(u,v))
    if z not in terms:terms[z]=f'({tu}*{tv})'
  if len(terms)==size:break
 left=set(range(len(W)));out=[]
 while left:
  u=max(terms,key=lambda u:sum(u[i] in anchor for i in left));hit={i for i in left if u[i] in anchor}
  assert hit
  left-=hit;out.append(terms[u])
 return out,len(terms)
n=6;op=[[a for b in range(n)] for a in range(n)];op[3][4]=5;op[4][3]=5
M0={0,1,2};A={5};Fs=[{3},{4}]
mods=maximal(n,op,M0,A);assert mods==[{0,1,2,3},{0,1,2,4}]
for M in mods:
 for W in Fs:
  if not M&W:
   assert all(hull(M|{w},op)&A for w in W)
   print('split conflict',sorted(M),sorted(W),cover(M,W,op,A))
assert not (hull(M0|{3},op)&A) and not (hull(M0|{4},op)&A) and hull(M0|{3,4},op)&A
r=random.Random(2189);counts=[0,0,0,0,0]
for trial in range(100):
 n=6;op=[[r.randrange(n) for _ in range(n)] for _ in range(n)];A={5};base={0}
 for M in maximal(n,op,base,A):
  counts[0]+=1
  for W in ({1},{2,3},{3,4},{1,2,4}):
   if M&W:continue
   counts[1]+=1
   assert all(hull(M|{w},op)&A for w in W)
   t,k=cover(M,W,op,A);counts[2]+=len(t);counts[3]+=k;counts[4]+=len(t)>1
print('100 random finite universal-algebra tests maximal models,negative families,cover terms,term maps,multi-term',counts)
cycle=(0,2,3,1);W=(1,2);vals={W:'w'};todo=[W]
while todo:
 u=todo.pop();v=tuple(cycle[x] for x in u)
 if v not in vals:vals[v]='rot('+vals[u]+')';todo.append(v)
assert all(len(set(v))==2 for v in vals)
assert not any(all(x==3 for x in v) for v in vals)
assert all(any(v[i]==3 for v in vals) for i in range(2))
print('strict finite cover',[(v,t) for v,t in vals.items() if 3 in v])
