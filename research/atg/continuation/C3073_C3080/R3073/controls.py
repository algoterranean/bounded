"""Dynamic shared-pool router fixture on actual raw Val and native Q.
Uses fixed literal common prefix/suffix scaffold, NOT full arbitrary pool compiler."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
F0=N.encode_formula([[(0,True)]])
F1=N.encode_formula([[(0,False)]])
j=next(i for i,(x,y) in enumerate(zip(F0,F1)) if x!=y)
assert F0[:j]==F1[:j] and F0[j+1:]==F1[j+1:]
prefix,suffix=F0[:j],F0[j+1:]; m=6
nxt=1
def new():
 global nxt
 s=nxt;nxt+=1;return s
pre=[new() for _ in range(len(prefix)+1)]
suf=[[new() for _ in range(len(suffix)+1)] for a in range(m)]
groups={}
def chain(key):
 s=new();start=s;g=[]
 for _ in range(m):
  if nxt%2:new()
  u,v=new(),new();g.append((s,u,v));s=u
 groups[key]=g
 return start
route=[chain(('route',i)) for i in (0,1)]
end=[chain(('end',i)) for i in range(m)]
q=nxt+1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5;zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act): rows[N.scan_index(s,a,zero)]=N.Row(d,act)
put(0,0,pre[0],move)
for i,b in enumerate(prefix):put(pre[i],b+1,pre[i+1],move)
for b in (0,1):
 put(pre[-1],b+1,route[b],stay)
 for j,(s,u,v) in enumerate(groups[('route',b)]):
  put(s,b+1,u,stay);put(v,b+1,suf[j][0],move)
for j in range(m):
 for i,b in enumerate(suffix):put(suf[j][i],b+1,suf[j][i+1],move)
 put(suf[j][-1],3,end[j],stay)
 for s,u,v in groups[('end',j)]:
  put(s,3,u,stay);put(v,3,q,stay)
def scan(key):
 return key[1]+1 if key[0]=='route' else 3
pos={key:tuple(q+1+N.scan_index(s,scan(key),zero)*(N.width(q)+22)+N.width(q)-1 for s,u,v in g)
     for key,g in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[p] for ps in pos.values() for p in ps)
# Exact literal switch bits in full physical code; other rows fixed.
def vals(g):return tuple(E[p] for p in pos[g])
def obs():
 x=[vals(key) for key in groups]
 return sum(map(sum,x))%2,(sum(a[0]*a[1] for a in x)+vals(('route',0))[0]*vals(('route',1))[0])%2
obs0=obs()
used=set();targets={}
def select(g,allowed):
 assert not any(vals(g))
 yes=[]
 for d in product((0,1),repeat=len(allowed)):
  if not any(d):continue
  for k,v in zip(allowed,d):E[pos[g][k]]=v
  if obs()==obs0:yes.append(d)
  for k in allowed:E[pos[g][k]]=0
 assert yes and (len(yes)+1)%2==0
 d=yes[0]
 for k,b in zip(allowed,d):
  if b:
   E[pos[g][k]]=1
   s,u,v=groups[g][k];put(s,scan(g),v,stay)
 assert obs()==obs0
 return min(k for k,b in zip(allowed,d) if b),len(yes)+1
def alloc(b):
 assert b not in targets
 j,f=select(('route',b),[k for k in range(m) if k not in used])
 assert j not in used
 used.add(j);targets[b]=j
 return j,f
def run(F,submitted,w):
 # exact physical rows maintained by literal destination-bit edits; verify
 # final full serialization + parser independently after all updates.
 P=(q,rows);mach=N.Machine(F,5,q,lambda s,a,b:rows[N.scan_index(s,a,b)])
 H=[Q.snap(mach)]
 while mach.s<q:
  mach.step();H.append(Q.snap(mach));assert mach.t<=q+1
 sign=mach.s==q
 d=10
 rec=Q.build(E,F,H,d,w if sign else None)
 ok=Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(submitted),rec,P)
 assert ok==(sign or not N.raw_verify(F,submitted))
 return sign,ok,rec
a,fa=alloc(0)
assert run(F0,(),(1,))[1]
assert not run(F0,(1,),(1,))[1]
_,fpa=select(('end',a),list(range(m)))
s,ok,x=run(F0,(),(1,));assert s and ok
b,fb=alloc(1)
assert a!=b and run(F0,(),(1,))[2]==x
assert run(F1,(),(0,))[1]
assert not run(F1,(0,),(0,))[1]
_,fpb=select(('end',b),list(range(m)))
assert run(F0,(),(1,))[2]==x
s,ok,_=run(F1,(0,),(0,));assert s and ok
assert E==bytearray(N.serialize(rows,q,5))
assert N.parse(E,5)==(q,tuple(rows))
print('actual pooled states',q,'switch slots per group',m,'allocated targets',a,b,
      'even fibers',fa,fpa,fb,fpb,'native Q checks',8,
      'global observation preserved; prior actual A packet identical')
