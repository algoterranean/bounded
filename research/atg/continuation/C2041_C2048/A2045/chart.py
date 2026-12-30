import sys,itertools,copy
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;S,q,src=T.compile_source(('guard_start',),T.guard_step)
def solve(E):
 B={}
 for v,r in E:
  while v:
   k=v.bit_length()-1
   if k not in B:B[k]=(v,r);break
   w,t=B[k];v^=w;r^=t
  if not v and r:return None
 x=0
 for k,(v,r) in sorted(B.items()):
  if ((x&v).bit_count()&1)!=r:x|=1<<k
 return x
def form(x,sk):
 j=0;C=[]
 for c in sk:
  cc=[]
  for v in c:cc.append((v,(x>>j)&1));j+=1
  C.append(tuple(cc))
 return tuple(C)
sk=((0,1),(1,));L=sum(map(len,sk))
def key(x):return T.src_run(S,N.encode_formula(form(x,sk)))[0]
base=key(0);pos={}
for i in range(L):
 K=key(1<<i);ds=[j for j,(a,b) in enumerate(zip(base,K)) if a!=b];assert len(ds)==1;pos[ds[0]]=i
def get(x):return tuple(b^((x>>pos[j])&1) if j in pos else b for j,b in enumerate(base))
assert all(get(x)==key(x) for x in range(1<<L))
def chart(rows,q,E,cap):
 trans=lambda s,a,w:rows[N.scan_index(s,a,w)]
 M=N.Machine(get(solve(E)),5,q,trans);pending=[(M,E,0)];leaves=[];same=0
 while pending:
  M,cs,k=pending.pop()
  while M.s<q:
   assert M.t<cap
   i=M.h-1;j=pos.get(i);w=tuple(d.get(h,0) for d,h in zip(M.tapes,M.head))
   if j is not None:
    opts=[(b,cs+[(1<<j,b)]) for b in (0,1) if solve(cs+[(1<<j,b)]) is not None]
    rr=[trans(M.s,1+(base[i]^b),w) for b,_ in opts]
    if len(opts)==2 and rr[0]!=rr[1]:
     for _,new in opts:
      B=copy.deepcopy(M);B.F=get(solve(new));B.step();pending.append((B,new,k+1))
     break
    if len(opts)==2:same+=1
   M.F=get(solve(cs));M.step()
  else:leaves.append((cs,k,T.P.snap(M)))
 return leaves,same
def rows_for(branch):
 q=2 if branch else 1;rows=[]
 for s in range(q):
  for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
   acts=list(w)+([2]+[1]*5)
   if branch:
    if s==0:dest=1 if a==2 else 0
    else:
     dest=q;acts[5]=1
     if a==2:acts[6]=2
   else:dest=q if a==3 else 0
   rows.append(N.Row(dest,tuple(acts)))
 return q,rows
E=[((1<<L)-1,0)]
for branch in (True,False):
 q,rows=rows_for(branch);leaves,same=chart(rows,q,E,len(base)+10);seen=0
 for x in range(1<<L):
  if x.bit_count()%2:continue
  hits=[r for cs,k,r in leaves if all((x&v).bit_count()%2==b for v,b in cs)];assert len(hits)==1
  M=N.Machine(get(x),5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);M.run(len(base)+10)
  assert T.P.snap(M)==hits[0];seen+=1
 print('action chart',branch,'leaves',len(leaves),'max independent split',max(k for cs,k,r in leaves),'ignored ambiguous reads',same,'verified inputs',seen)
