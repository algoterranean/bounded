from pathlib import Path
from itertools import combinations,product
import random
p=(Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py').resolve();D={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def norm(c):
 s=frozenset(c)
 return None if any((i,1-b) in s for i,b in s) else s
def clauses(F):return {x for c in dec(F) if (x:=norm(c)) is not None}
def avoid(g):return frozenset((i,1-b) for i,b in g)
def guarded(A,F):
 n=width(F);a=width(A);AC=clauses(A);FC=clauses(F)
 lit=[(i,b) for i in range(n) for b in (0,1)]
 gs=[()]+[(v,) for v in lit]+[(u,v) for u,v in combinations(lit,2) if u[0]!=v[0]]
 out=[]
 for off in range(n-a+1):
  for g in gs:
   av=avoid(g)
   if all((c:=norm(tuple(av)+tuple((i+off,b) for i,b in C))) is None or c in FC for C in AC):out.append((off,g))
 return out
def residual(A,F):
 P=guarded(A,F);AV={avoid(g) for off,g in P};C=clauses(F)
 R=AV|{c for c in C if not any(a<=c for a in AV)}
 return P,R
def feasible(n,C):
 adj=[set() for _ in range(2*n)]
 for c in C:
  if not c:return False
  assert len(c)<=2
  v=[i*2+b for i,b in c]
  if len(v)==1:v*=2
  x,y=v;adj[x^1].add(y);adj[y^1].add(x)
 def reach(x,y):
  Q=[x];seen={x}
  for a in Q:
   if a==y:return True
   for z in adj[a]:
    if z not in seen:seen.add(z);Q.append(z)
  return False
 return not any(reach(2*i,2*i+1) and reach(2*i+1,2*i) for i in range(n))
def two_sat(n,C):
 if not feasible(n,C):return None
 C=set(C);x=[]
 for i in range(n):
  a=frozenset(((i,0),));b=0 if feasible(n,C|{a}) else 1
  C.add(frozenset(((i,b),)));x.append(b)
 assert feasible(n,C);return mark(x)
def classify(A,F):
 P,R=residual(A,F)
 if any(len(c)>2 for c in R):return 'unknown',None
 w=two_sat(width(F),R)
 if w is not None:assert Q.val(F,w);return 'yes',w
 return 'no',P
def project(A,F,w,P=None):
 if P is None:
  k,P=classify(A,F);assert k=='no'
 assert Q.val(F,w);x=raw.unmark(w)
 for off,g in P:
  if all(x[i]==b for i,b in g):
   z=mark(x[off:off+width(A)]);assert Q.val(A,z);return z
 raise AssertionError('satisfying residual contradicts 2SAT result')
def gcopy(A,off,g):return tuple(tuple(avoid(g))+tuple((i+off,b) for i,b in c) for c in dec(A))
rng=random.Random(2293);yes=no=unknown=trans=0;maxbits=0
A=enc((((0,1),(1,1),(2,1)),((0,0),(1,1)),((2,1),)))
for _ in range(100):
 off1=2;off2=rng.choice((2,5));g1=((0,rng.randrange(2)),);g2=((0,rng.randrange(2)),(1,rng.randrange(2)))
 C=gcopy(A,off1,g1)+gcopy(A,off2,g2)
 for j in range(rng.randrange(1,6)):
  C+=(tuple((rng.randrange(2),rng.randrange(2)) for _ in range(rng.randrange(1,3))),)
 C+=(tuple(avoid(g1))+((2,1),(3,1),(4,1)),)
 F=enc(C);k,w=classify(A,F)
 assert k!='unknown'
 S=[x for x in allw(F) if Q.val(F,mark(x))]
 if k=='yes':
  assert Q.val(F,w) and S;yes+=1
 else:
  no+=1
  for x in S:project(A,F,mark(x),w);trans+=1
 maxbits=max(maxbits,len(F))
F=enc(gcopy(A,2,((0,1),))+gcopy(A,5,((1,1),))+(((0,1),(1,1)),))
k,P=classify(A,F);assert k=='no'
for x in allw(F):
 if Q.val(F,mark(x)):project(A,F,mark(x),P);trans+=1
no+=1
F=enc((((0,1),(1,1),(2,1),(3,1)),))
assert classify(A,F)[0]=='unknown';unknown+=1
tw=0
for _ in range(150):
 n=rng.randrange(1,6);C={frozenset((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,3))) for j in range(rng.randrange(0,10))}
 ans=two_sat(n,C);brute=any(all(any(x[i]==b for i,b in c) for c in C) for x in product((0,1),repeat=n))
 assert (ans is not None)==brute;tw+=1
print('actual guarded 2SAT fallback',yes,no,unknown,'projected ambient witnesses',trans,'max bits',maxbits,'2SAT brute checks',tw)
def deletion(C,cap):
 X=set()
 while True:
  trip=next((sorted({i for i,b in c}-X)[:3] for c in sorted(C,key=lambda a:tuple(sorted(a))) if len({i for i,b in c}-X)>2),None)
  if trip is None:return sorted(X)
  X.update(trip)
  if len(X)>cap:return None
def backdoor(n,C,cap):
 X=deletion(C,cap)
 if X is None:return 'unknown',None
 for vals in product((0,1),repeat=len(X)):
  pin=dict(zip(X,vals));D={frozenset(((i,b),)) for i,b in pin.items()}
  for c in C:
   if any(i in pin and pin[i]==b for i,b in c):continue
   D.add(frozenset((i,b) for i,b in c if i not in pin))
  w=two_sat(n,D)
  if w is not None:return 'yes',w
 return 'no',None
C=gcopy(A,4,((0,1),(1,1)))+tuple(((v,1),(2,s),(3,t)) for v in (0,1) for s,t in product((0,1),repeat=2))
F=enc(C);P,R=residual(A,F)
assert any(len(c)>2 for c in R)
k,w=backdoor(width(F),R,3*((len(F)+len(A)+2).bit_length()-1));assert k=='no'
tr=0
for x in allw(F):
 if Q.val(F,mark(x)):
  assert any(all(x[i]==b for i,b in g) and Q.val(A,mark(x[off:off+width(A)])) for off,g in P);tr+=1
assert tr>0
print('actual strict protected backdoor NO',len(F),'bits',len(deletion(R,100)),'backdoor vars',tr,'ambient projections')
rng=random.Random(2293);tests=yes=no=unknown=0;approx=0
for _ in range(180):
 n=rng.randrange(3,9);C={frozenset((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,6))) for _ in range(rng.randrange(1,10))}
 C={c for c in C if norm(c) is not None}
 X=deletion(C,n);assert X is not None
 opt=min(len(Y) for k in range(n+1) for Y in combinations(range(n),k) if all(len({i for i,b in c}-set(Y))<=2 for c in C))
 assert len(X)<=3*opt;approx+=1
 cap=rng.randrange(n+1);tag,w=backdoor(n,C,cap)
 brute=any(all(any(x[i]==b for i,b in c) for c in C) for x in product((0,1),repeat=n))
 if tag=='unknown':assert len(X)>cap;unknown+=1
 elif tag=='yes':
  assert brute and all(any(raw.unmark(w)[i]==b for i,b in c) for c in C);yes+=1
 else:assert not brute;no+=1
 tests+=1
print('backdoor exact bounded controls',tests,yes,no,unknown,'approx checks',approx)
