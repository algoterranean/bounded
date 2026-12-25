#!/usr/bin/env python3
"""Direct term-quotient check for both actual top-level term definitions."""
import json
from pathlib import Path
from encoder597 import Encoder,canon,digest,C,ZERO
P=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,separators=(',',':'),sort_keys=True)+'\n')
O=P/'r734_stage88';D=P/'r734_stage89_symbolic';D.mkdir(exist_ok=True)
old=read(O/'delta_manifest.json');base=read(O/'model.json');M=read(O/'manifest.json');R=read(O/'review.json')
orig=read(P/'mix734_stage89_manifest.json');reg=read(P/'mix734_stage89_review.json')
r=next(r for r in orig['records'] if r['id']=='R734.def.unit713')
M['records'].append(r);R['entries'].append(next(x for x in reg['entries'] if x['id']==r['id']))
assert old['records']==[dict(id=s['id'],sha256=digest(s)) for s in M['records'][:-1]]
e=Encoder(M['records']);e.remember_term(C);e.remember_term(ZERO)
for s in M['records']:e.collect(s['formula'])
ts=e.terms;parents={t:t for t in ts};log=[]
def find(x):
 while x!=parents[x]:parents[x]=parents[parents[x]];x=parents[x]
 return x
def union(x,y,reason=None):
 x,y=find(x),find(y)
 if x==y:return False
 if y<x:x,y=y,x
 parents[y]=x
 if reason:log.append(dict(left=x,right=y,reason=reason))
 return True
a0=base['values']
for v in old['variables']:
 if v['kind']=='equality' and a0[v['id']-1]:union(*map(canon,v['terms']))
union(*map(canon,r['formula']['eq']),dict(root=r['id']))
rnd=0
while True:
 rnd+=1;changed=False;funcs={}
 for s,t in ts.items():
  if 'fun'not in t:continue
  k=t['fun'],tuple(find(canon(x)) for x in t['args'])
  if k in funcs:changed|=union(s,funcs[k],dict(congruence=[t,ts[funcs[k]]]))
  else:funcs[k]=s
 if not changed:break
def E(a,b):return find(canon(a))==find(canon(b))
for v in old['variables']:
 if v['kind']=='equality':assert E(*v['terms'])==a0[v['id']-1],('old equality changed',v['id'])
rel={}
def rk(a):return a['rel'],tuple(find(canon(x)) for x in a['args'])
for v in old['variables']:
 if v['kind']=='relation':
  key=rk(v['formula']);val=a0[v['id']-1];assert rel.setdefault(key,val)==val
def F(f):
 if 'eq'in f:return E(*f['eq'])
 if 'rel'in f:return rel.get(rk(f),False)
 op=next(iter(f))
 if op=='bool':return f[op]
 if op=='not':return not F(f[op])
 a=list(map(F,f[op]))
 if op=='and':return all(a)
 if op=='or':return any(a)
 if op=='implies':return not a[0] or a[1]
 if op=='iff':return a[0]==a[1]
 raise ValueError(op)
for v in old['variables']:
 if v['kind']!='equality':assert F(v['formula'])==a0[v['id']-1]
for s in M['records']:assert F(s['formula']),s['id']
for s in M['records']:
 if s['id'] in ('R734.exclude.unit713','R734.exclude.mix734'):
  t=s['formula']['not']['eq'][0]['args'][1];assert E(t,ZERO)
write(D/'manifest.json',M);write(D/'review.json',R)
write(D/'symbolic_quotient.json',dict(schema='R734-finite-semantic-quotient-v1',manifest_sha256=digest(M),old_model_sha256=digest(base),terms=[dict(term=t,representative=ts[find(k)]) for k,t in sorted(ts.items())],merges=log,roots=len(M['records']),rounds=rnd,scope='No full CNF emitted; all actual named term/function/relation congruences and source/type roots evaluated true in this finite quotient; old truth bits preserved.',authentication='conditional'))
print('R734 direct symbolic stage89 check:',len(ts),'terms,',len(set(map(find,ts))),'classes,',len(funcs),'function keys,',len(rel),'old relation keys,',len(M['records']),'roots,',len(log),'new merges; old bits preserved; both genuine terms symbolic zero; no full CNF emitted.')
