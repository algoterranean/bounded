"""Independent finite clause-DAG split and restriction checks, not native W."""
from itertools import product
import random
r=random.Random(1451)

def C(*xs): return frozenset(xs)
def res(a,b,v):
 if v in a and -v in b: return (a-{v})|(b-{-v})
 if -v in a and v in b: return (a-{-v})|(b-{v})
 raise ValueError((a,b,v))
def val(c,a): return int(any(a[abs(x)]==(x>0) for x in c))
def sat(cs):
 vs=sorted({abs(x) for c in cs for x in c})
 return any(all(val(c,dict(zip(vs,b))) for c in cs) for b in product((0,1),repeat=len(vs)))
def verify(ps,initial):
 for i,(c,ty,arg) in enumerate(ps):
  if ty=='in': assert c in initial
  elif ty=='w': assert 0<=arg<i and ps[arg][0]<=c
  else:
   a,b,v=arg; assert 0<=a<i and 0<=b<i and res(ps[a][0],ps[b][0],v)<=c
 assert not ps[-1][0]

def restrict(ps, beta, input_side):
 out=[]; mp={}; tags={}
 for i,(c,k,arg) in enumerate(ps):
  if any(abs(x) in beta and beta[abs(x)]==(x>0) for x in c):continue
  d=frozenset(x for x in c if abs(x) not in beta)
  if k=='in':q=(d,'in',None);tags[len(out)]=input_side[c]
  elif k=='w':q=(d,'w',mp[arg])
  else:
   j,l,v=arg
   if v in beta:
    # A false pivot literal selects residual parent; any extra literals that
    # would satisfy this parent would also satisfy the conclusion.
    c1=ps[j][0]; c2=ps[l][0]
    q=(d,'w',mp[next(z for z,cl in [(j,c1),(l,c2)] if z in mp and frozenset(x for x in cl if abs(x) not in beta)<=d)])
   else:
    q=(d,'r',(mp[j],mp[l],v))
  mp[i]=len(out);out.append(q)
 return out,tags

def split(ps,X,Y,tags):
 out=[[],[]]; side={}; ptr={}
 def proj(c,s):return frozenset(x for x in c if abs(x) in (X if s==0 else Y))
 for i,(c,k,arg) in enumerate(ps):
  if k=='in':
   s=tags[i];assert proj(c,s)==c;q=(c,'in',None)
  elif k=='w':
   s=side[arg];q=(proj(c,s),'w',ptr[arg])
  else:
   j,l,v=arg; p=0 if v in X else 1
   if side[j]!=p or side[l]!=p:
    z=j if side[j]!=p else l;s=side[z];q=(proj(c,s),'w',ptr[z])
   else:
    s=p;q=(proj(c,s),'r',(ptr[j],ptr[l],v))
  side[i]=s;ptr[i]=len(out[s]);out[s].append(q)
 s=side[len(ps)-1];return s,out[s]

def sat_proof(cs,seed=0):
 # Simple complete resolution closure for tiny finite controls.
 ps=[(c,'in',None) for c in cs]; seen={c:i for i,(c,_,_) in enumerate(ps)}
 if C() in seen:return ps[:seen[C()]+1]
 i=0
 while i<len(ps):
  c=ps[i][0]
  js=list(range(i));r.shuffle(js)
  for j in js:
   d=ps[j][0]
   for v in sorted({abs(x) for x in c if -x in d}):
    e=res(c,d,v)
    if any(-x in e for x in e) or e in seen:continue
    seen[e]=len(ps);ps.append((e,'r',(i,j,v)))
    if not e:return ps
  i+=1
 return None

def AND(out,a,b):return [C(-out,a),C(-out,b),C(out,-a,-b)]
# Deliberately mixed derivation; no trivial initial A contradiction hidden in split.
A=[C(1),C(-1)]; B=[C(2)]; g=AND(3,1,2); cs=A+B+g
P=[(c,'in',None) for c in cs]
for a,b,v in [(3,1,1),(5,0,1),(6,7,3),(8,2,2)]: P.append((res(P[a][0],P[b][0],v),'r',(a,b,v)))
verify(P,set(cs)); assert not P[-1][0]
checks=0
for beta in ({2:0},{2:1}):
 ps,tags=restrict(P,beta,{c:int(c in B) for c in cs}); initial={ps[i][0] for i in tags}
 verify(ps,initial); X={1,3};Y={2};s,out=split(ps,X,Y,tags)
 allowed={ps[i][0] for i,t in tags.items() if t==s}
 verify(out,allowed);assert not sat(allowed)
 if beta[2]:assert s==0
 checks+=1
# Random source-like split gate constraints; A or B is made unsat, then gates are fresh.
for _ in range(90):
 A=[C(1,2), C(-1,2), C(1,-2), C(-1,-2)] if r.randrange(2)==0 else [C(1,2)]
 B=[C(3),C(-3)] if sat(A) else [C(3,4)]
 gx=AND(5,1,2);gy=AND(6,3,4);gm=AND(7,5,6)
 cs=A+B+gx+gy+gm
 ps=sat_proof(cs); assert ps;verify(ps,set(cs))
 results=[]
 for b in (0,1):
  beta={6:b}; pp,tags=restrict(ps,beta,{c:int(c in B or c in gy) for c in cs})
  initial={pp[i][0] for i in tags}
  verify(pp,initial); X={1,2,5,7};Y={3,4,6};s,out=split(pp,X,Y,tags)
  allowed={pp[i][0] for i,t in tags.items() if t==s}
  verify(out,allowed); assert not sat(allowed); results.append(s); checks+=1
 if sat(B): assert 0 in results
 if sat(A): assert 0 not in results
# Check exact local integer quotient identities on all Boolean assignments
alg=0
for _ in range(120):
 a=C(*r.sample([2,-2,3,-3,4,-4],r.randrange(7)));b=C(*r.sample([2,-2,3,-3,4,-4],r.randrange(7)))
 for bits in product((0,1),repeat=4):
  e=dict(zip(range(1,5),bits)); va=1-val(a,e);vb=1-val(b,e);v=e[1]
  assert 1-val(a|b,e)==vb*(1-val(a|{1},e))+va*(1-val(b|{-1},e))==va*vb
  alg+=1
print(f'checked restricted/projection refutations={checks}; exact integer Boolean resolution evaluations={alg}')
