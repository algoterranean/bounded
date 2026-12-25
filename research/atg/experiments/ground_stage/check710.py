#!/usr/bin/env python3
"""Check compressed or compact delta stage's literal and symbolic quotient model."""
from pathlib import Path
import json,gzip,hashlib,sys
from solve602 import parse,check
from encoder597 import canon,digest
def load(p):
 p=Path(p)
 if p.suffix=='.gz':
  with gzip.open(p,'rt') as g:return json.load(g)
 return json.loads(p.read_text())
def run(meta,manifest,cnf,model):
 S=load(meta);M=load(manifest);A=load(model);raw,n,C=parse(cnf)
 assert A['dimacs_sha256']==hashlib.sha256(raw).hexdigest()
 assert S['manifest_sha256']==digest(M); assert len(S['variables'])==n
 vals=A['values'];assert check(n,C,vals)==len(C)
 eq={};rel={};gates=[]
 for v in S['variables']:
  val=vals[v['id']-1]
  if v['kind']=='equality':eq[tuple(sorted(map(canon,v['terms'])))]=val
  elif v['kind']=='relation':rel[canon(v['formula'])]=val
  else:assert v['kind']=='gate';gates.append((v['formula'],val))
 ts=[canon(t) for t in S['terms']];par={x:x for x in ts}
 def find(x):
  while x!=par[x]:par[x]=par[par[x]];x=par[x]
  return x
 for (x,y),a in eq.items():
  if a:par[find(x)]=find(y)
 assert len(eq)==len(ts)*(len(ts)+1)//2
 for (x,y),a in eq.items():assert a==(find(x)==find(y))
 funcs={};rels={}
 for t in S['terms']:
  if 'fun'in t:
   k=t['fun'],tuple(find(canon(x)) for x in t['args']);o=find(canon(t));assert funcs.setdefault(k,o)==o
 for k,a in rel.items():
  r=json.loads(k);k=r['rel'],tuple(find(canon(x)) for x in r['args']);assert rels.setdefault(k,a)==a
 def E(A):
  if 'eq'in A:return eq[tuple(sorted(map(canon,A['eq'])))]
  if 'rel'in A:return rel[canon(A)]
  q=next(iter(A))
  if q=='bool':return A[q]
  if q=='not':return not E(A[q])
  s=list(map(E,A[q]))
  if q=='and':return all(s)
  if q=='or':return any(s)
  if q=='implies':return not s[0] or s[1]
  if q=='iff':return s[0]==s[1]
  raise ValueError(q)
 for f,a in gates:assert E(f)==a
 roots={}
 for r in M['records']:assert E(r['formula']);roots[r['kind']]=roots.get(r['kind'],0)+1
 summ=dict(authentication=S['authentication'],terms=len(ts),classes=len(set(map(find,ts))),clauses=len(C),variables=n,functions=len(funcs),relations=len(rels),gates=len(gates),roots=roots)
 print('R710 independently checked symbolic quotient',json.dumps(summ,sort_keys=True))
 return summ
if __name__=='__main__':run(*sys.argv[1:])
