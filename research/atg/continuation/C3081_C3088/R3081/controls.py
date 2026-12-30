"""Two-layer actual native router fixture with repeated switches per target.
A fixed shared literal scanner scaffold compresses long deterministic stretches;
the two differing raw-bit depths are genuine dynamically allocated pools."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
F0=N.encode_formula([[(0,True)],[(0,True)]])
F1=N.encode_formula([[(0,False)],[(0,False)]])
j0,j1=[i for i,(a,b) in enumerate(zip(F0,F1)) if a!=b]
prefix=F0[:j0]; mid=F0[j0+1:j1]; suffix=F0[j1+1:]
assert prefix==F1[:j0] and mid==F1[j0+1:j1] and suffix==F1[j1+1:]
B=2; h=4; nxt=1
def new():
 global nxt
 s=nxt;nxt+=1;return s
def scan_chain(seq):
 return [new() for _ in range(len(seq)+1)]
pre=scan_chain(prefix); middle=[scan_chain(mid) for _ in range(B)]; endscan=[scan_chain(suffix) for _ in range(B)]
groups={}
def switch_chain(key,count):
 s=new();start=s;g=[]
 for j in range(count):
  if nxt%2:new()
  u,v=new(),new();g.append((s,u,v));s=u
 groups[key]=g
 return start
route={}
for l,parents in ((0,[0]),(1,range(B))):
 for x,b in product(parents,(0,1)):
  route[l,x,b]=switch_chain(('r',l,x,b),B*h)
ends=[switch_chain(('e',j),h) for j in range(B)]
q=nxt+1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5;zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act):
 rows[N.scan_index(s,a,zero)]=N.Row(d,act)
def scan(seq,nodes):
 for i,b in enumerate(seq):put(nodes[i],b+1,nodes[i+1],move)
put(0,0,pre[0],move)
scan(prefix,pre)
for ns in middle:scan(mid,ns)
for ns in endscan:scan(suffix,ns)
for (l,x,b),start in route.items():
 parent=pre[-1] if l==0 else middle[x][-1]
 put(parent,b+1,start,stay)
 for i,(s,u,v) in enumerate(groups[('r',l,x,b)]):
  target=i//h
  dest=middle[target][0] if l==0 else endscan[target][0]
  put(s,b+1,u,stay)
  put(v,b+1,dest,move)
for j in range(B):
 put(endscan[j][-1],3,ends[j],stay)
 for s,u,v in groups[('e',j)]:
  put(s,3,u,stay);put(v,3,q,stay)
def symbol(key):
 return 3 if key[0]=='e' else key[-1]+1
pos={g:tuple(q+1+N.scan_index(s,symbol(g),zero)*(N.width(q)+22)+N.width(q)-1 for s,u,v in rows0)
     for g,rows0 in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[i] for ps in pos.values() for i in ps)
def blockbits(g,j):return tuple(E[i] for i in pos[g][j*h:(j+1)*h])
def obs():
 blocks=[blockbits(g,j) for g in groups for j in range(len(pos[g])//h)]
 # A linear parity and one global quadratic observation. Restricting to
 # one block leaves one quadratic product and output rank ≤2.
 return (sum(map(sum,blocks))%2,(sum(b[0]*b[1] for b in blocks)+
         blockbits(('r',0,0,0),0)[0]*blockbits(('r',1,0,1),1)[0])%2)
obs0=obs()
used=[set(),set()]
fibers=[];deltas=[];activated=[]
def activate(g,j):
 # All-zero relevant router chain; only preselected target block may vary.
 assert not any(E[i] for i in pos[g])
 valid=[]
 for b in product((0,1),repeat=h):
  for i,x in enumerate(b):E[pos[g][j*h+i]]=x
  if obs()==obs0:valid.append(b)
  for i in range(h):E[pos[g][j*h+i]]=0
 assert len(valid)%2==0 and len(valid)>1
 b=next(b for b in valid if any(b))
 for i,x in enumerate(b):
  if x:
   E[pos[g][j*h+i]]=1
   s,u,v=groups[g][j*h+i];put(s,symbol(g),v,stay)
 fibers.append(len(valid));deltas.append(b);activated.append((g,j))
 assert obs()==obs0
 assert blockbits(g,j)==b
 assert all(not E[i] for k,i in enumerate(pos[g]) if k//h!=j)
def alloc(l,parent,b,j):
 assert j not in used[l];activate(('r',l,parent,b),j)
 used[l].add(j)
def real_run(F,submitted,w):
 M=N.Machine(F,5,q,lambda s,a,v:rows[N.scan_index(s,a,v)])
 H=[Q.snap(M)]
 while M.s<q:
  M.step();H.append(Q.snap(M));assert M.t<=q+1
 sign=M.s==q
 rec=Q.build(E,F,H,12,w if sign else None)
 ok=Q.check_q(E,Q.mark(F),Q.mark([1]*12),Q.mark(submitted),rec,(q,rows))
 assert ok==(sign or not N.raw_verify(F,submitted))
 return sign,ok,rec
# Actual dynamic prefix choices, target labels deliberately crossed.
assert F0[j0]==0 and F0[j1]==0 and F1[j0]==1 and F1[j1]==1
alloc(0,0,0,1);alloc(1,1,0,0)
assert real_run(F0,(),(1,))[1]
assert not real_run(F0,(1,),(1,))[1]
activate(('e',0),0)
s,ok,r0=real_run(F0,(),(1,));assert s and ok
alloc(0,0,1,0)
assert real_run(F0,(),(1,))[2]==r0
alloc(1,0,1,1)
assert real_run(F0,(),(1,))[2]==r0
assert real_run(F1,(),(0,))[1]
assert not real_run(F1,(0,),(0,))[1]
activate(('e',1),0)
assert real_run(F0,(),(1,))[2]==r0
s,ok,_=real_run(F1,(0,),(0,));assert s and ok
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
print('actual two-layer router states',q,'target nodes per layer',B,'switches per target',h,
      'layer assignments F0 (1,0) F1 (0,1)','even fibers',fibers,
      'native Q checks',9,'full earlier actual F0 packet preserved across each allocation and repair')
print('active repeated target switch patterns',deltas)
