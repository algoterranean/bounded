from pathlib import Path
from itertools import product
import random
p=(Path(__file__).resolve().parents[2]/'C2233_C2240/A2237/check.py').resolve();D={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2237)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def flatten(b,x):return sum(v<<(k*b) for k,v in enumerate(x))
def comp(b,x,k):return (x>>(b*k))&((1<<b)-1)
def check(b,S,R,c,a,plans):
 if not S or not R or min(b,c,a)<1 or len(plans)!=len(R):return None
 d=len(S[0]);limit=1<<b
 if d<1 or any(len(x)!=d or any(not 0<=v<limit for v in x) for x in S+R):return None
 templates={}
 for r,(rows,ds,gs) in zip(R,plans):
  if len(rows)!=d or len(ds)!=d or len(gs)!=d:return None
  if any(not 0<=j<len(S) for j in rows) or any(not 0<=v<limit for v in ds):return None
  if min(gs)!=0 or set(gs)!=set(range(max(gs)+1)):return None
  for k in range(d):
   if r[k]!=(S[rows[k]][k]^ds[k]):return None
   if any(gs[j]==gs[k] and rows[j]!=rows[k] for j in range(k)):return None
  key=(tuple(ds),tuple(gs));h=max(gs)+1
  n=1
  for _ in range(h):
   if n>a//c:return None
   n*=c
  templates[key]=n
  if sum(templates.values())>a:return None
 return templates
def splice(b,S,R,c,a,plans,F,A,w):
 templates=check(b,S,R,c,a,plans);assert templates is not None
 d=len(S[0]);B=b*d;Sf=[flatten(b,s) for s in S];Rf=[flatten(b,r) for r in R]
 assert F==left(make(B,Sf,c)) and A==make(B,Rf,a) and Q.val(F,w)
 z,ans=unpack(B,Sf,c,mark(raw.unmark(w)[1:]))
 pads=[];lookup={}
 for (ds,gs),_ in templates.items():
  for idx in product(range(c),repeat=max(gs)+1):
   lookup[ds,gs,idx]=len(pads)
   pads.append(flatten(b,[comp(b,z[idx[gs[k]]],k)^ds[k] for k in range(d)]))
 out=[]
 for rows,ds,gs in plans:
  idx=[0]*(max(gs)+1);p=[]
  for k,j in enumerate(rows):
   i,v=ans[j];idx[gs[k]]=i;p.append(comp(b,v,k))
  out.append((lookup[tuple(ds),tuple(gs),tuple(idx)],flatten(b,p)))
 result=pack(B,Rf,a,pads,out);assert Q.val(A,result)
 return result
rng=random.Random(2253);n=reject=largest=0
for b,d,c,L,groups in [(2,2,2,3,(0,1)),(2,3,1,2,(0,1,2)),(2,3,2,3,(0,0,1))]:
 S=[(s,)*d for s in range(L)];a=c**(max(groups)+1);ds=tuple(rng.randrange(1<<b) for _ in range(d))
 R=[];plans=[]
 for x in product(range(L),repeat=max(groups)+1):
  rows=tuple(x[g] for g in groups);R.append(tuple(S[j][k]^ds[k] for k,j in enumerate(rows)));plans.append((rows,ds,groups))
 B=b*d;Sf=[flatten(b,s) for s in S];Rf=[flatten(b,r) for r in R];F=left(make(B,Sf,c));A=make(B,Rf,a)
 assert len(R)*c>a*len(S)
 assert check(b,S,R,c,a-1,plans) is None;reject+=1
 invalid=list(plans);rows,ds0,gs=invalid[0];invalid[0]=(rows,tuple((v^1) if k==0 else v for k,v in enumerate(ds0)),gs)
 assert check(b,S,R,c,a,invalid) is None;reject+=1
 for _ in range(3):
  z=[rng.randrange(1<<B) for _ in range(c)];indices=[rng.randrange(c) for _ in S]
  w=pack(B,Sf,c,z,[(i,s^z[i]) for s,i in zip(Sf,indices)])
  splice(b,S,R,c,a,plans,F,A,mark((0,)+raw.unmark(w)));n+=1
 largest=max(largest,len(F),len(A))
 print('splice case',d,c,L,'groups',groups,'anchor rows',len(R),'paid palette',a,flush=True)
print('actual raw ordinary-response splicing',n,'transports',reject,'rejects','max bits',largest)
