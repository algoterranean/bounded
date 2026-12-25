#!/usr/bin/env python3
"""Explicit old-quotient completion of actual new type-only stage, no SAT search."""
from pathlib import Path
import json,hashlib
from encoder597 import canon,digest
from solve602 import parse,check
P=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,separators=(',',':'),sort_keys=True)+'\n')
O=P/'g719_target85';D=P/'r734_stage87'
old=read(O/'delta_manifest.json');new=read(D/'delta_manifest.json')
base=read(O/'model.json');m=read(D/'manifest.json')
raw,n,cs=parse(D/'stage.cnf');_,n0,c0=parse(O/'stage.cnf')
a0=base['values'];assert check(n0,c0,a0)==len(c0)
assert cs[:len(c0)]==c0 and new['variables'][:n0]==old['variables']
oldts={canon(t):t for t in old['terms']};par={t:t for t in oldts}
def find(x):
 while x!=par[x]:par[x]=par[par[x]];x=par[x]
 return x
for v in old['variables']:
 if v['kind']=='equality' and a0[v['id']-1]:
  x,y=map(canon,v['terms']);par[find(x)]=find(y)
classes={t:find(t) for t in oldts}
zero={'const':'0'};cc={'const':'c'};w0={'fun':'Wshort606','args':[cc,zero]}
assert canon(w0) in oldts
forced=[]
for r in m['records'][-2:]:
 assert r['kind']=='type_exclusion'
 w,one=r['formula']['not']['eq'];t=w['args'][1]
 assert all(s.get('fun')!=t['fun'] for s in old['terms'])
 assert all(canon(s) in oldts for s in t['args'])
 classes[canon(t)]=find(canon(zero));classes[canon(w)]=find(canon(w0))
 forced.append(dict(term=t,assigned_class_representative=zero,why='fresh source application; actual complete standard value not demanded by this finite stage'))
assert set(classes)=={canon(t) for t in new['terms']}
funcs={}
for t in new['terms']:
 if 'fun'in t:
  key=t['fun'],tuple(classes[canon(s)] for s in t['args']);o=classes[canon(t)]
  assert funcs.setdefault(key,o)==o
def E(a,b):return classes[canon(a)]==classes[canon(b)]
rel={canon(v['formula']):a0[v['id']-1] for v in old['variables'] if v['kind']=='relation'}
def F(f):
 if 'eq'in f:return E(*f['eq'])
 if 'rel'in f:return rel[canon(f)]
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
 if v['kind']=='equality':b=E(*v['terms'])
 elif v['kind']=='relation':b=rel[canon(v['formula'])]
 else:b=F(v['formula'])
 a.append(b)
assert a[:n0]==a0 and check(n,cs,a)==len(cs)
for r in m['records']:assert F(r['formula'])
write(D/'model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=hashlib.sha256(raw).hexdigest(),variables=n,clauses=len(cs),values=a))
write(D/'quotient_extension.json',dict(schema='R734-explicit-old-quotient-extension-v1',old_model_sha256=digest(base),old_variables=n0,new_terms=forced,preserved_all_old_bits=True,new_model_sha256=digest(a),scope='Finite actual conditional stage model only. The positive raw term values have explicitly nonstandard symbolic classes; no equality-to-zero source root asserted.'))
print('R734 explicit quotient extension, all',n0,'old bits preserved;',n,'new total bits;',len(cs),'clauses checked; both new genuine source terms assigned old zero class.')
