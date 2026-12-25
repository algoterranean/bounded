"""Authentic helper-only extension, no old conditional native roots.

Uses independently reviewed exact theorem instances and actual formation
matrices, and keeps the prior reviewed arithmetic stage stable.
"""
from pathlib import Path
import json
from hashlib import sha256
from encoder597 import encode,dimacs,load_bases,digest
from solve602 import parse,solve,check
from check602 import run
D=Path(__file__).resolve().parent
def load(s):return json.loads((D/s).read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)+'\n')
def build(name,prev_path,manifest_path,registry_path,new_manifest,new_registry,bases):
 old=load(manifest_path);reg=load(registry_path);prev=load(prev_path)
 new=load(new_manifest);nr=load(new_registry)
 assert all(r['provenance']['status']=='reviewed' for r in old['records']+new['records'])
 old['records'].extend(new['records']);reg['entries'].extend(nr['entries'])
 write(D/(name+'_manifest.json'),old);write(D/(name+'_review.json'),reg)
 s=encode(old,reg,prev,False,load_bases([D/x for x in bases]))
 out=D/(name+'_stage');out.mkdir(exist_ok=True)
 write(out/'stage.json',s);(out/'stage.cnf').write_text(dimacs(s))
 raw,n,C=parse(out/'stage.cnf');a=solve(n,C)
 assert a is not None
 check(n,C,a);write(out/'root602_model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=sha256(raw).hexdigest(),variables=n,clauses=len(C),values=a))
 print('Reviewed helper extension:',len(s['terms']),'terms',n,'variables',len(C),'clauses')
 run(out,D/(name+'_manifest.json'))
 return out
if __name__=='__main__':
 build('reviewed610','arithmetic597_stage/stage.json','arithmetic596.json','arithmetic596_review.json','bit605_ground_review_proposed.json','bit605_ground_review609.json',['arithmetic596_basis.json','bit605_theorem_basis.json'])
if __name__=='__main__' and (D/'append605_ground_review609.json').exists():
 build('append610','reviewed610_stage/stage.json','reviewed610_manifest.json','reviewed610_review.json','append605_ground_review_proposed.json','append605_ground_review609.json',['arithmetic596_basis.json','bit605_theorem_basis.json','append605_theorem_basis.json'])
