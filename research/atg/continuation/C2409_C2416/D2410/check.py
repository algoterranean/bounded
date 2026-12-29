"""Actual marked raw threshold queries and a fixed quadratic literal generator.
No new PCM positive model is fabricated by these finite controls."""
from pathlib import Path
import sys,itertools,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def parse(raw):
 if len(raw)%3:return None
 ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)];i=0;out=[];width=0
 while i<len(ts):
  if ts[i]!=0:return None
  i+=1;c=[]
  while i<len(ts) and ts[i]!=1:
   if ts[i] not in (2,3):return None
   sign=int(ts[i]==2);i+=1;a=i
   while i<len(ts) and ts[i]==4:i+=1
   if i==a or i>=len(ts) or ts[i]!=5:return None
   j=i-a-1;width=max(width,j+1);c.append((j,sign));i+=1
  if i>=len(ts):return None
  out.append(tuple(c));i+=1
 return tuple(out),width

def threshold(rows,k):
 # Fixed DP rectangle independent of k; canonical tag variable at end
 # makes each queried threshold raw string distinct.
 l=len(rows);assert 0<=k<=l+1
 fs=[parse(P.unmark(f)) if P.unmark(f) is not None else None for f in rows]
 off=[];v=l
 for p in fs:
  off.append(v)
  if p is not None:v+=p[1]
 d0=v;D=l+2
 def d(i,j):return d0+i*D+j
 tag=d0+(l+1)*D+k
 clauses=[]
 for i,p in enumerate(fs):
  if p is None:clauses.append(((i,0),));continue
  for cl in p[0]:clauses.append(((i,0),)+tuple((off[i]+x,b) for x,b in cl))
 for j in range(D):clauses.append(((d(0,j),int(j==0)),))
 for i in range(1,l+1):
  clauses.append(((d(i,0),1),))
  for j in range(1,D):
   # z = a OR (b AND s), 4 fixed clauses
   z,a,b,s=d(i,j),d(i-1,j),d(i-1,j-1),i-1
   clauses += [((a,0),(z,1)),((b,0),(s,0),(z,1)),((z,0),(a,1),(b,1)),((z,0),(a,1),(s,1))]
 clauses.append(((d(l,k),1),));clauses.append(((tag,1),(tag,0)))
 return P.mark(N.encode_formula(clauses)),fs,off,d0,D,tag

def lift(rows,k,mask,ws):
 F,fs,off,d0,D,tag=threshold(rows,k);l=len(rows)
 if sum(mask)<k:return None
 a=[0]*(tag+1);a[:l]=mask
 for i,p in enumerate(fs):
  if mask[i]:
   w=ws[i]
   if p is None or not N.raw_verify(P.unmark(rows[i]),w):return None
   a[off[i]:off[i]+len(w)]=w
 for i in range(l+1):
  for j in range(D):a[d0+i*D+j]=int(sum(mask[:i])>=j)
 return F,P.mark(a)

def project(rows,k,F,w):
 F0,fs,off,d0,D,tag=threshold(rows,k);assert F==F0
 a=P.unmark(w)
 if a is None or not N.raw_verify(P.unmark(F),a):return None
 mask=a[:len(rows)];ws=[None]*len(rows)
 for i,p in enumerate(fs):
  if mask[i]:
   assert p is not None
   ws[i]=a[off[i]:off[i]+p[1]]
   assert N.raw_verify(P.unmark(rows[i]),ws[i])
 assert sum(mask)>=k
 return mask,ws

def simple(j):
 return P.mark(N.encode_formula((((0,1),),)+(((0,1),(0,0)),)*j))
def binary_path(l):
 lo,hi=0,l+1;out=[]
 while hi-lo>1:
  k=(lo+hi)//2;out.append(k)
  lo=k # all rows satisfiable, so all k <= l true
 return out

# Fixed native 2-work-tape generator writes m^2 zero bits then marker.
# No runtime-sized transition table: 4-state literal finite machine.
def gen_code():
 q=4;rows=[]
 for s,a,w in itertools.product(range(q),range(4),itertools.product(range(3),repeat=2)):
  d=q+1;ac=(w[0],w[1],1,1,1,0)
  if s==0:d=1;ac=(2,w[1],2,2,1,0)
  elif s==1:
   if a==3:d=2;ac=(0,w[1],0,0,1,0)
   elif a in (1,2):d=1;ac=(1,w[1],2,2,1,0)
  elif s==2:
   if a==0:
    if w[0]==2:d=q;ac=(w[0],w[1],1,1,1,2)
    elif w[0]==1:d=3;ac=(w[0],w[1],2,1,1,0)
   else:d=2;ac=(w[0],w[1],0,1,1,0)
  elif s==3:
   if a==3:d=2;ac=(w[0],w[1],0,0,1,0)
   elif a in (1,2):d=3;ac=(w[0],w[1],2,1,1,1)
  rows.append(N.Row(d,ac))
 return N.serialize(rows,q,2)
E=gen_code();q,rs=N.parse(E,2)
def run_gen(m):
 M=N.Machine([1]*m,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);M.run(4*(m+3)**2)
 assert M.s==q and M.out==[0]*(m*m)+[1] and M.t>=m*m+1
 return bytearray(M.out),M.t

r0=P.mark(N.encode_formula((((0,1),),)))
r1=P.mark(N.encode_formula((((0,0),),)))
r2=P.mark(N.encode_formula(((),))) # impossible
r3=P.mark(())
r4=P.mark(N.encode_formula((((2,1),(2,0)),)))
r5=P.mark((1,1)) # malformed
stats=dict(rosters=0,masks=0,threshold_queries=0,lifted=0,projection=0,mutations=0,
 fixed_generator_runs=0,missing_row=0,missing_path=0)
for rows,ws in (([r0,r1,r2,r3,r4,r5],[(1,),(0,),(),(),(0,0,0),()]),
                 ([r0,r0,r1,r3],[(1,),(1,),(0,),()]),([],[])):
 l=len(rows);stats['rosters']+=1
 for k in range(l+2):
  F,*_=threshold(rows,k);stats['threshold_queries']+=1
  for mask in itertools.product((0,1),repeat=l):
   stats['masks']+=1
   good=sum(mask)>=k and all(not mask[i] or N.raw_verify(P.unmark(rows[i]),ws[i]) for i in range(l))
   v=lift(rows,k,mask,ws)
   assert (v is not None)==good
   if v is not None:
    raw,w=v;assert P.unmark(raw) and N.raw_verify(P.unmark(raw),P.unmark(w));stats['lifted']+=1
    mm,ww=project(rows,k,raw,w);assert tuple(mm)==mask;stats['projection']+=1
    bad=bytearray(w);bad[len(bad)-1]=0;assert project(rows,k,raw,bad) is None;stats['mutations']+=1
for m in range(1,12):
 k,t=run_gen(m);stats['fixed_generator_runs']+=1
 rows=[simple(j) for j in range(m)]
 prefix=[k,simple(0),simple(1)]
 if m>3:
  j=next(i for i,f in enumerate(rows) if f not in prefix)
  assert N.raw_verify(P.unmark(rows[j]),(1,));stats['missing_row']+=1
 # threshold path tagging + deterministic all-YES endpoint
 path=binary_path(m);queries=[threshold(rows,j)[0] for j in path];assert len({bytes(f) for f in queries})==len(path)
 if len(path)>2:
  prior=[k,queries[0]]
  j=next(i for i,f in enumerate(queries) if f not in prior)
  t0=path[j];v=lift(rows,t0,[1]*m,[(1,)]*m);assert v is not None and project(rows,t0,*v)
  stats['missing_path']+=1
print(stats)
