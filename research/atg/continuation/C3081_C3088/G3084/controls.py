"""Actual dynamic pool, structural cut certificate for high downstream AND count."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3073_C3080/R3073/controls.py').read_text()
a=s.index('# Exact literal switch bits')
b=s.index('used=set();targets={}',a)
s=s[:a]+'''# Actual observation DAG takes literal physical switch positions as
# variable inputs. Fixed code bits are constants. No arbitrary opaque gate.
def vals(g):return tuple(E[p] for p in pos[g])
dag=[];index={};cuts={}
def add(op,*args):
 i=len(dag);dag.append((op,args));return i
def X(a,b):return add('xor',a,b)
def A(a,b):return add('and',a,b)
def Z():return add('const',0)
def XO(ls):
 z=Z()
 for a in ls:z=X(z,a)
 return z
for g in groups:
 index[g]=[add('input',p) for p in pos[g]]
for g,x in index.items():
 a=XO(x);b=A(x[0],x[1]);cuts[g]=(a,b,X(a,b))
aa=XO([v[0] for v in cuts.values()])
bb=XO([v[1] for v in cuts.values()])
cc=XO([v[2] for v in cuts.values()])
outputs=[aa,bb,cc]
# Many actual nonlinear downstream observation gates, not dummy rows:
# every listed output is observed. Shared circuit mixing all groups.
for x,y,z in cuts.values():
 outputs.extend([A(X(aa,z),X(bb,x)),A(X(aa,y),X(cc,z)),
                 A(X(bb,z),X(cc,x))])
def evaluate():
 out=[]
 for op,args in dag:
  if op=='input':v=E[args[0]]
  elif op=='const':v=args[0]
  elif op=='xor':v=out[args[0]]^out[args[1]]
  else:
   assert op=='and';v=out[args[0]]&out[args[1]]
  out.append(v)
 return out
def obs():
 a=evaluate();return tuple(a[i] for i in outputs)
def cutvals(g):
 a=evaluate();return tuple(a[i] for i in cuts[g])
def deps(i):return dag[i][1] if dag[i][0] in ('and','xor') else ()
def ancestors(xs):
 seen=set();todo=list(xs)
 while todo:
  i=todo.pop()
  if i not in seen:seen.add(i);todo.extend(deps(i))
 return seen
def certificate(g):
 cut=set(cuts[g]);src=set(index[g]);up=ancestors(cut)
 live=[];blocked=[]
 for i,(op,args) in enumerate(dag):
  h=(i in src) or any(live[j] for j in deps(i));live.append(h)
  b0=(i in src) or any(blocked[j] for j in deps(i))
  blocked.append(b0 and i not in cut)
 assert all(not blocked[i] for i in outputs)
 def charge(S):return sum(dag[i][0]=='and' and all(live[j] for j in deps(i)) for i in S)
 t=charge(up);rawcharge=charge(ancestors(outputs))
 assert t==1 and rawcharge>m
 # Actual cut basis: last wire is exact XOR of first two.
 a,b,c=cuts[g];assert dag[c]==('xor',(a,b))
 return t,2,rawcharge
certs={g:certificate(g) for g in groups}
print('actual full observation DAG',len(dag),'outputs',len(outputs),
      'ANDs',sum(op=='and' for op,_ in dag),'per-block cut charge',sorted(set(certs.values())),
      flush=True)
obs0=obs()
'''+s[b:]
s=s.replace(' yes=[]\n for d in product', ''' cut0=cutvals(g)
 t,r,raw=certs[g];assert t+r<len(allowed)
 yes=[]
 for d in product''')
s=s.replace('  if obs()==obs0:yes.append(d)', '''  if cutvals(g)==cut0:
   assert obs()==obs0;yes.append(d)''')
s=s.replace(' assert obs()==obs0\n return min',' assert cutvals(g)==cut0 and obs()==obs0\n return min')
s=s.replace("'global observation preserved; prior actual A packet identical'","'all downstream observation outputs and cut basis preserved; prior actual A packet identical'")
exec(compile(s,'cutpool3084','exec'),{'__file__':__file__,'__name__':'__main__'})
