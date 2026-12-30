"""Exact local path predicate certificate on explicit Boolean source trees.
ANF uses square-free monomial masks in GF2[x]/(x_i²-x_i), sparse explicit
degree/size cap. Only selected predicates compiled; other branches untouched.
"""
from dataclasses import dataclass
from itertools import product
def Const(v):return ('c',int(v))
def Var(i):return ('v',i)
def X(a,b):return ('x',a,b)
def M(a,b):return ('m',a,b)
def ev(e,x):
 op,*v=e
 if op=='c':return v[0]
 if op=='v':return x[v[0]]
 a,b=(ev(i,x) for i in v)
 return a^b if op=='x' else a&b
def anf(e,cap=10000):
 op,*v=e
 if op=='c':return frozenset({0} if v[0] else ())
 if op=='v':return frozenset({1<<v[0]})
 a,b=(anf(i,cap) for i in v)
 if op=='x':return a^b
 if len(a)*len(b)>cap:raise ValueError('uncharged expansion')
 z=set()
 for u in a:
  for w in b:z.symmetric_difference_update((u|w,))
 return frozenset(z)
def deg(a):return max((x.bit_count() for x in a),default=0)
def peval(a,x):
 mask=sum(v<<i for i,v in enumerate(x))
 return sum((m&mask)==m for m in a)%2
@dataclass(frozen=True)
class Leaf:
 tag:str
@dataclass(frozen=True)
class Node:
 pred:tuple
 no:object
 yes:object
def run(T,x):
 while isinstance(T,Node):T=T.yes if ev(T.pred,x) else T.no
 return T.tag
def certify(T,x,cap=10000):
 path=[]
 while isinstance(T,Node):
  p=anf(T.pred,cap);v=ev(T.pred,x)
  assert peval(p,x)==v
  path.append((p,v));T=T.yes if v else T.no
 return path,T.tag
def verify(T,packet,h):
 path,tag=packet
 for p,v in path:
  if not isinstance(T,Node) or v not in (0,1) or any(a>=1<<h for a in p):return False
  try:q=anf(T.pred)
  except ValueError:return False
  if p!=q:return False
  T=T.yes if v else T.no
 return isinstance(T,Leaf) and T.tag==tag
def matches(path,x):return all(peval(p,x)==v for p,v in path)
def fiber(T,h):
 x0=(0,)*h;cert=certify(T,x0);assert verify(T,cert,h)
 path,leaf=cert;D=sum(deg(p) for p,_ in path)
 out=[]
 for x in product((0,1),repeat=h):
  if matches(path,x):
   assert run(T,x)==leaf;out.append(x)
 return D,out,cert
