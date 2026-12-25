#!/usr/bin/env python3
"""Exact positive equality-root extension of a fixed finite actual quotient."""
from pathlib import Path
import json,hashlib,sys
from encoder597 import canon,digest
from solve602 import parse,check
def read(p):return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,separators=(',',':'),sort_keys=True)+'\n')
def extend(O,D):
 old=read(O/'delta_manifest.json');new=read(D/'delta_manifest.json');base=read(O/'model.json')
 m=read(D/'manifest.json');ro,n0,c0=parse(O/'stage.cnf');raw,n,cs=parse(D/'stage.cnf')
 a0=base['values'];assert check(n0,c0,a0)==len(c0)
 assert cs[:len(c0)]==c0 and new['variables'][:n0]==old['variables']
 suffix=m['records'][len(old['records']):]
 assert all('eq'in r['formula'] and r['kind']=='pv_instance' for r in suffix)
 ts={canon(t):t for t in new['terms']};par={t:t for t in ts};log=[]
 def find(x):
  while x!=par[x]:par[x]=par[par[x]];x=par[x]
  return x
 def union(x,y,reason=None):
  x,y=find(x),find(y)
  if x==y:return False
  if y<x:x,y=y,x
  par[y]=x
  if reason:log.append(dict(left=x,right=y,reason=reason))
  return True
 for v in old['variables']:
  if v['kind']=='equality' and a0[v['id']-1]:union(*map(canon,v['terms']))
 for r in suffix:union(*map(canon,r['formula']['eq']),dict(root=r['id']))
 rounds=0
 while True:
  rounds+=1;changed=False;funcs={}
  for key,t in ts.items():
   if 'fun'not in t:continue
   k=t['fun'],tuple(find(canon(x)) for x in t['args'])
   if k in funcs:changed|=union(key,funcs[k],dict(congruence=[t,ts[funcs[k]]]))
   else:funcs[k]=key
  if not changed:break
 def E(a,b):return find(canon(a))==find(canon(b))
 for v in old['variables']:
  if v['kind']=='equality' and E(*v['terms'])!=a0[v['id']-1]:
   print('R734 no old-model extension: forced old equality change',v['id']);return 2
 rel={}
 def rk(a):return a['rel'],tuple(find(canon(x)) for x in a['args'])
 for v in old['variables']:
  if v['kind']=='relation':
   key=rk(v['formula']);val=a0[v['id']-1]
   if key in rel and rel[key]!=val:return 2
   rel[key]=val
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
 a=[]
 for v in new['variables']:
  if v['kind']=='equality':val=E(*v['terms'])
  else:val=F(v['formula'])
  a.append(val)
 assert a[:n0]==a0 and check(n,cs,a)==len(cs)
 for r in m['records']:assert F(r['formula'])
 write(D/'model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=hashlib.sha256(raw).hexdigest(),variables=n,clauses=len(cs),values=a))
 write(D/'quotient_extension.json',dict(schema='R734-positive-root-congruence-extension-v1',old_model_sha256=digest(base),old_variables=n0,roots=[r['id'] for r in suffix],congruence_merge_log=log,rounds=rounds,preserved_all_old_bits=True,new_model_sha256=digest(a)))
 print('R734 positive-root explicit quotient extension: old',n0,'bits preserved; new',n,'bits;',len(cs),'clauses;',len(log),'new class merges;',rounds,'closure rounds.')
 return 0
if __name__=='__main__':sys.exit(extend(Path(sys.argv[1]),Path(sys.argv[2])))
