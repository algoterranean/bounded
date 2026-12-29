"""Actual G2012 packed-Q full chronological scans and public graph contracts."""
from pathlib import Path
import sys,itertools,random
from functools import reduce
p=Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'
sys.path.insert(0,str(p))
import outer as Q
N=Q.N;P=Q.P;rng=random.Random(2142)
stats=dict(literal_tables=0,literal_rows=0,live_edges=0,cycle_residual_rank=0,
           discovered_vectors=0,rejected_weights=0,genuine_Q=0,
           physical_steps=0,packed_bits=0,scalar_folds=0,matrix_folds=0,
           dead_states=0)
scans=list(itertools.product(range(4),range(3),range(3),range(3),range(3),range(3)))
def graph(parsed,feature):
 q,rows=parsed;E=[];adj=[[] for _ in range(q+2)];rev=[[] for _ in adj]
 for s in range(q):
  for a,*w in scans:
   rr=rows[N.scan_index(s,a,w)];v=rr.dest;f=feature(s,a,w,rr)
   E.append((s,v,f));adj[s].append((v,f));rev[v].append(s)
 def reach(st,nexts):
  seen=set(st);queue=list(st)
  for u in queue:
   for v in nexts(u):
    if v not in seen:seen.add(v);queue.append(v)
  return seen
 live=reach([0],lambda s:[v for v,f in adj[s]])&reach([q,q+1],lambda s:rev[s])
 LE=[(s,v,f) for s,v,f in E if s in live and v in live]
 stats['live_edges']+=len(LE);stats['dead_states']+=q+2-len(live)
 return live,adj,LE
def rank(xs):
 piv={}
 for a in xs:
  while a:
   j=a.bit_length()-1
   if j in piv:a^=piv[j]
   else:piv[j]=a;break
 return len(piv)
def dot(a,b):return (a&b).bit_count()%2
def scalar_contract(parsed,feature,dim):
 live,adj,E=graph(parsed,feature);R={0:0};queue=[0]
 assert 0 in live
 for u in queue:
  for v,f in adj[u]:
   if v in live and v not in R:R[v]=R[u]^f;queue.append(v)
 assert set(R)==live
 delta=[f^R[u]^R[v] for u,v,f in E]
 rk=rank(delta);stats['cycle_residual_rank']+=rk
 # Gaussian constraints reduce to independent basis rows; enumerate small
 # diagnostic annihilator only, general basis obtained by standard elim.
 ann=[lam for lam in range(1<<dim) if all(not dot(lam,z) for z in set(delta))]
 assert len(ann)==1<<(dim-rk)
 for lam in ann:
  assert all(dot(lam,f)==dot(lam,R[u]^R[v]) for u,v,f in E)
 bad=set(range(1<<dim))-set(ann)
 for lam in bad:
  assert any(dot(lam,f)!=dot(lam,R[u]^R[v]) for u,v,f in E)
 stats['discovered_vectors']+=len(ann);stats['rejected_weights']+=len(bad)
 return R,ann
def feature(s,a,w,rr):
 v=rr.dest;A=rr.actions
 fs=(A[0]&1,A[6]&1,a&1,(s^v)&1,w[0]&1,A[7]&1,((s^v)>>2)&1,1)
 return sum(x<<i for i,x in enumerate(fs))
def scalar_machine(phi,yes):
 q=8;rows=[]
 for s in range(q):
  for a,*w in scans:
   if s<4:v=s+1
   elif s==4:v=5+(a&1)
   elif s in (5,6):v=s if w[4]==1 else 7
   else:v=q if yes else q+1
   x=(a+w[0])&1;y=x^phi[s]^phi[v]
   # Actual requested action labels expose x and x XOR potential delta.
   acts=(x,0,0,0,0,2 if s<4 else 1,y,1,1,1,1)
   rows.append(N.Row(v,acts))
 return N.serialize(rows,q,5)
def mprod(A,B):
 return sum((sum(((A>>(2*i+k))&1)*((B>>(2*k+j))&1) for k in range(2))%2)<<(2*i+j) for i in range(2) for j in range(2))
I=9;GL=[I]+[a for a in range(16) if a!=I and any(mprod(a,b)==I and mprod(b,a)==I for b in range(16))]
assert len(GL)==6
def inv(a):return next(b for b in GL if mprod(a,b)==mprod(b,a)==I)
genA,genB=next((a,b) for a in GL for b in GL if mprod(a,b)!=mprod(b,a))
def matrix_feature(s,a,w,rr):return GL[rr.actions[2]*3+rr.actions[3]]
def matrix_machine(yes):
 q=18;rows=[]
 for s in range(q):
  stage,g=divmod(s,6);old=GL[g]
  for a,*w in scans:
   if stage<2:
    destv=mprod(genA if a&1 else genB,old);dst=(stage+1)*6+GL.index(destv)
   else:dst=q if yes else q+1;destv=genA if yes else genB
   label=mprod(destv,inv(old));idx=GL.index(label)
   acts=(0,0,idx//3,idx%3,0,2,1,1,1,1,1)
   rows.append(N.Row(dst,acts))
 return N.serialize(rows,q,5)
def matrix_contract(parsed):
 live,adj,E=graph(parsed,matrix_feature);G={0:I};queue=[0]
 for u in queue:
  for v,A in adj[u]:
   if v in live and v not in G:G[v]=mprod(A,G[u]);queue.append(v)
 assert set(G)==live and all(mprod(A,G[u])==G[v] for u,v,A in E)
 return G
def unpack_scan(E,Fm,U,z):
 # Source fold over genuine monolithic packet itself, not supplied runner rows.
 assert Q.qcheck(E,U,Fm,bytearray(),z)
 parsed=N.parse(E,5);q,table=parsed;F=Q.unmark(Fm);n=len(F)
 rec=Q.decode(E,Fm,U,z,parsed);T=rec.t;W=rec.trace;pos=(q+2)*N.width(q)
 def take(k):
  nonlocal pos
  out=W[pos:pos+k];pos+=k;return out
 prev=None;edges=[]
 for t in range(T+1):
  s=P.unhot(take(q+2));h=P.unhot(take(n+2));H=tuple(P.unhot(take(T+1)) for _ in range(5))
  C=[]
  for k in range(5):
   c=[]
   for j in range(T+1):
    v=P.val(take(2))
    if v:c.append((j,v))
   C.append(tuple(c))
  row=t,s,h,H,tuple(C)
  if prev:
   _,ss,hh,HH,CC=prev;a=N.read_input(F,hh);w=tuple(dict(CC[k]).get(HH[k],0) for k in range(5))
   rr=table[N.scan_index(ss,a,w)]
   assert P.step(prev,rr,F)==row
   edges.append((ss,a,w,rr))
  prev=row
 assert pos==len(W)-1
 return rec,edges
def genuine(E,F,witness,expect):
 parsed=N.parse(E,5);q,rows=parsed;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:
  M.step();R.append(P.snap(M));assert len(R)<100
 rec=P.build(E,F,R,4,witness if expect else None);Fm=Q.mark(F);U=Q.mark((1,)*4);z=Q.packet(rec)
 assert Q.qcheck(E,U,Fm,bytearray(),z,parsed)
 c,edges=unpack_scan(E,Fm,U,z)
 assert c.yes==expect and len(edges)==rec.t
 stats['genuine_Q']+=1;stats['physical_steps']+=rec.t;stats['packed_bits']+=len(z)
 return c,edges
forms=[((),()),((((0,1),),),(1,)),((((1,0),),),(0,0)),((((0,0),(2,1)),),(0,0,0))]
for _ in range(5):
 phi=[rng.randrange(2) for _ in range(10)]
 for yes in (False,True):
  E=scalar_machine(phi,yes);parsed=N.parse(E,5);stats['literal_tables']+=1;stats['literal_rows']+=len(parsed[1])
  R,ann=scalar_contract(parsed,feature,8)
  assert 3 in ann # nontrivial combination of write/move action features
  for C,w in forms:
   F=N.encode_formula(C);rec,edges=genuine(E,F,w,yes);agg=reduce(int.__xor__,(feature(*e) for e in edges),0)
   terminal=parsed[0] if rec.yes else parsed[0]+1
   for lam in ann:
    assert dot(lam,agg)==dot(lam,R[terminal]) # R initial=0
    stats['scalar_folds']+=1
for yes in (False,True):
 E=matrix_machine(yes);parsed=N.parse(E,5);stats['literal_tables']+=1;stats['literal_rows']+=len(parsed[1])
 G=matrix_contract(parsed)
 for C,w in forms:
  rec,edges=genuine(E,N.encode_formula(C),w,yes);prod=I
  for e in edges:prod=mprod(matrix_feature(*e),prod)
  assert prod==G[parsed[0] if yes else parsed[0]+1]
  stats['matrix_folds']+=1
print(stats)
