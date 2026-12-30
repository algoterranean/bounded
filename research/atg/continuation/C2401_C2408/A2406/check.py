from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
# Number counts, including padded zeros.
count=0
for n in range(9):
 for x in product((0,1),repeat=n):
  for a in range(n+3):
   y=[sum(x[:i]) for i in range(a+1)]
   assert y[0]==0
   assert all(y[i+1]==y[i]+(x[i] if i<n else 0) for i in range(a))
   count+=1
# Explicit tree MFVP, non-powers of two and a=0.
tree=0
for a in range(7):
 for leaves in product((0,1),repeat=a):
  for gates in product((0,1),repeat=max(0,a-1)):
   Y=[0]*(2*a);Y[a:]=leaves
   for x in range(a-1,0,-1):
    Y[x]=(Y[2*x]&Y[2*x+1]) if gates[x-1] else (Y[2*x]|Y[2*x+1])
   assert all(Y[x+a]==leaves[x] for x in range(a))
   assert all(Y[x]==((Y[2*x]&Y[2*x+1]) if gates[x-1] else (Y[2*x]|Y[2*x+1])) for x in range(1,a))
   tree+=1
# all digraphs on ≤3 vertices; recurrence vs independent length-bounded paths.
graph=uni=0
for a in range(4):
 for E in product((0,1),repeat=a*a):
  Y=[{0}];Pth={0}
  for z in range(a):
   old=Y[-1]
   Y.append(old|{x for x in range(a) if any(E[y*a+x] for y in old if y<a)})
   Pth={x for y in Pth if y<a for x in range(a) if E[y*a+x]}
   assert Pth<=Y[-1]
   assert Y[-1]==set().union(*Y)
  guard=all(sum(E[y*a+x] for x in range(a))<=1 for y in range(a))
  if guard:
   reached={0};v=0
   for z in range(a):
    nxt=[x for x in range(a) if v is not None and v<a and E[v*a+x]]
    v=nxt[0] if nxt else None
    if v is not None:reached.add(v)
    assert reached==Y[z+1]
   uni+=1
  graph+=1
# Finite numeric menus with actual native Q checks and output projection.
F=P.enc((((0,1),),))
E,ep,u=P.compile_portfolio(((1,),))
z,w,t=P.run_portfolio(E,ep,u,((1,),),F)
assert Q.val(F,Q.mark(w))
menu=[]
for a,b in product(range(3),repeat=2):
 candidate=z if (a,b)==(2,1) else bytearray()
 ok=Q.qcheck(E,u,F,Q.mark((1,)),candidate,ep)
 menu.append((a,b,ok,candidate))
hits=[row for row in menu if row[2]]
assert len(hits)==1
cert=Q.decode(E,F,u,hits[0][3],ep)
assert cert is not None and cert.yes
print('counting arrays',count,'tree evaluation',tree,'directed graphs',graph,'functional graphs',uni,'actual Q menu',len(menu),'selected packet bits',len(z))
