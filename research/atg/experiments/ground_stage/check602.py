"""Independent literal model decode on an E597 stage, not PV axiom proof checking."""
from pathlib import Path
import hashlib,json,sys
from solve602 import parse,check
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False)
def run(dir,manifest):
 d=Path(dir);raw,n,C=parse(d/'stage.cnf')
 S=json.loads((d/'stage.json').read_text());M=json.loads(Path(manifest).read_text());A=json.loads((d/'root602_model.json').read_text())
 assert hashlib.sha256(raw).hexdigest()==A['dimacs_sha256']
 assert hashlib.sha256(canon(M).encode()).hexdigest()==S['manifest_sha256']
 a=A['values'];assert check(n,C,a)==len(C)
 eq={};rel={};gates=[]
 for v in S['variables']:
  b=a[v['id']-1];kind=v['kind']
  if kind=='equality':
   key=tuple(sorted(map(canon,v['terms'])));assert key not in eq;eq[key]=b
  elif kind=='relation':
   key=canon(v['formula']);assert key not in rel;rel[key]=b
  else:
   assert kind=='gate';gates.append((v['formula'],b))
 def E(x,y):return eq[tuple(sorted((canon(x),canon(y))))]
 def evalf(f):
  if 'eq'in f:return E(*f['eq'])
  if 'rel'in f:return rel[canon(f)]
  op=next(iter(f))
  if op=='bool':return f[op]
  if op=='not':return not evalf(f[op])
  q=list(map(evalf,f[op]))
  if op=='and':return all(q)
  if op=='or':return any(q)
  if op=='implies':return not q[0] or q[1]
  if op=='iff':return q[0]==q[1]
  raise ValueError(f)
 ts=S['terms'];keys=[canon(t) for t in ts];parent={k:k for k in keys}
 def find(x):
  while parent[x]!=x:
   parent[x]=parent[parent[x]];x=parent[x]
  return x
 for (x,y),b in eq.items():
  assert x in parent and y in parent
  if b:parent[find(x)]=find(y)
 assert len(eq)==len(ts)*(len(ts)+1)//2
 for (x,y),b in eq.items():assert b==(find(x)==find(y))
 funcs={}
 for t in ts:
  if 'fun' not in t:continue
  key=t['fun'],tuple(find(canon(x)) for x in t['args'])
  out=find(canon(t));assert funcs.setdefault(key,out)==out
 relations={}
 for text,b in rel.items():
  f=json.loads(text);key=f['rel'],tuple(find(canon(x)) for x in f['args'])
  assert relations.setdefault(key,b)==b
 for f,b in gates:assert evalf(f)==b
 roots={}
 for r in M['records']:
  assert evalf(r['formula']),r['id']
  roots[r['kind']]=roots.get(r['kind'],0)+1
 summary=dict(authentication=S['authentication'],terms=len(ts),classes=len(set(map(find,keys))),vars=n,clauses=len(C),functions=len(funcs),relations=len(relations),gates=len(gates),roots=roots)
 print('Independent decoded symbolic partial model:',json.dumps(summary,sort_keys=True))
 return summary
if __name__=='__main__':
 if len(sys.argv)!=3:raise SystemExit('usage: check602.py stage_dir manifest.json')
 run(sys.argv[1],sys.argv[2])
