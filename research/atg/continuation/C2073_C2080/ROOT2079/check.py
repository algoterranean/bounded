from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
F=[raw.encode(C) for C in ([((0,1),)], [((0,0),)], [((0,1),),((0,0),)], [((0,1),(1,1))], [()], [((0,0),(1,1))])]
V=[tuple(raw.mark(v) for v in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(v))) for f in F]
# finite genuine SAT fibers and abstract sign-core feasibility, not actual
# historical physical trace serialization or a hardness-family test.
count=cover=feasible=0
for x,y,h1 in itertools.product(range(16),range(16),(0,1)):
 i=(x+3*y)%len(F)
 w1=V[i][0] if V[i] and x%3==0 else ()
 valid1=raw.verify(F[i],w1)
 first_good=bool(V[i])==bool(h1)
 replies=V[i] if h1 else (() ,) if not valid1 else ()
 pred=[]
 for b in (0,1):
  ok=False
  for v in replies:
   j=(i+sum(v)+x+y)%len(F)
   w2=V[j][-1] if V[j] and y%2==0 else ()
   if x%4==0:j=i
   if j==i:
    # actual repeat sign is original h1; genuine YES can reuse v
    ok |= bool(h1) or not raw.verify(F[j],w2)
   else:
    ok |= bool(V[j]) if b else not raw.verify(F[j],w2)
   count+=1
  pred.append(ok)
 if first_good:
  assert any(pred);cover+=1
 feasible+=sum(pred)
print('actual raw two-round local existential feasibility',count,'ambient good union',cover,'possible final signs',feasible)
# exact finite inequality over balanced and biased populations: if all
# certified replies imply opposite sign, accuracy bound limits their mass.
checks=0
for n in range(2,36):
 for o in range(n+1):
  z=n-o
  for p0 in range(o+1):
   for p1 in range(z+1):
    # twice epsilon as integer, valid maximum of constant and masked accuracies
    e=max(abs(2*o-n),2*(z+p0)-n,2*(o+p1)-n,0)
    assert p0<=e and p1<=e and p0+p1<=2*e
    checks+=1
print('opposite-subset finite accuracy inequalities',checks)
checks=0
for r,p1,p2,obs in itertools.product(range(9),repeat=4):
 for e1,e2,e3 in [(0,0,0),(1,0,0),(1,1,1),(0,2,1)]:
  if r<=2*p1+2*e1 and p1<=2*p2+2*e2 and p2<=obs+4*e3:
   assert r<=4*obs+2*e1+4*e2+16*e3;checks+=1
print('second-stage and transport finite bounds',checks)
