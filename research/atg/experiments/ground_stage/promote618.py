"""Paper-review promotion of numeric type roots, ONLY with explicit independent review.

This is not a PV proof checker or permission to promote any other manifest.
It binds the exact formed library, actual proof reports and exact equivalence
statements reviewed independently. The original conditional stage remains as
an immutable record; the reviewed branch is re-encoded from arithmetic prefix.
"""
from pathlib import Path
import json,hashlib
from encoder597 import Encoder,validate_manifest,validate_registry,load_bases,digest,dimacs,OUTPUT
from numeric618 import validate_numeric_types
from solve602 import parse,solve,check
from check602 import run
D=Path(__file__).resolve().parent;ROOT=D.parents[1]
def load(s):return json.loads((D/s).read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)+'\n')
def main():
 proof=load('wshort617_equivalence_review.json')
 assert proof['schema']=='Wshort606-original-equivalence-paper-review-v1'
 assert proof['reviewer']=='Z617 independent mathematical review'
 assert proof['status']=='reviewed mathematical proof; not machine-checked PV derivation'
 assert proof['theorems']==['∀e,p (Wshort606(e,p)=1 ↔ W_run(e,p))','∀e (ValidShort606(e)=1 ↔ Valid(e))']
 assert proof['formation_basis_sha256']==digest(load('stream606_formation_basis.json'))
 assert proof['formation_library_sha256']==digest(load('stream606_library.json'))
 required=['results/L/cycle612.md','results/E/cycle613.md','results/R/cycle614.md','results/D/cycle616.md','results/Z/cycle617.md']
 assert set(proof['proof_files_sha256'])==set(required)
 for p in required:
  assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==proof['proof_files_sha256'][p]
 m=load('numeric618_manifest.json');registry=load('numeric618_review.json');old=load('arithmetic597_stage/stage.json')
 B=load('stream606_formation_basis.json')
 type_rs=[r for r in m['records'] if r['kind']!='pv_instance'];validate_numeric_types(type_rs,B['signature'])
 ordinary=dict(schema=m['schema'],records=[r for r in m['records'] if r['kind']=='pv_instance'])
 validate_manifest(ordinary,load_bases([D/'arithmetic596_basis.json',D/'stream606_formation_basis.json']))
 for r in type_rs:
  p=r['provenance'];p['status']='reviewed';p['equivalence_review_sha256']=digest(proof);p['equivalence_obligation']='discharged by exact Z617 paper-level universal formation/guard/parser/internal row-equivalence review; not machine-checked PV derivation'
 for e in registry['entries']:
  for r in type_rs:
   if e['id']==r['id']:
    e['record_sha256']=digest(r);e['status']='reviewed';e['reviewer']=proof['reviewer'];e['note']='Exact type formula under independently reviewed paper-level universal equivalence; formed original-equivalent native predicate, not formal PV proof.'
 assert validate_registry(m['records'],registry,False)=='externally_reviewed'
 vs,cs,ts=Encoder(m['records'],old).build()
 stage=dict(schema=OUTPUT,authentication='externally_reviewed',authentication_caveat='Numeric original-equivalent type roots authenticated by independent paper-level proof review of exact fixed definitions, not by a machine PV theorem prover; selected finite subset only.',manifest_sha256=digest(m),review_registry_sha256=digest(registry),records=[dict(id=r['id'],sha256=digest(r)) for r in m['records']],terms=ts,variables=vs,clauses=cs)
 out=D/'reviewed_native618_stage';out.mkdir(exist_ok=True)
 write(D/'reviewed_native618_manifest.json',m);write(D/'reviewed_native618_review.json',registry)
 write(out/'stage.json',stage);(out/'stage.cnf').write_text(dimacs(stage))
 raw,n,clauses=parse(out/'stage.cnf'); prior_model=load('numeric618_stage/root602_model.json')
 if prior_model['dimacs_sha256']==hashlib.sha256(raw).hexdigest():a=prior_model['values']
 else:a=solve(n,clauses)
 assert a is not None;check(n,clauses,a)
 write(out/'root602_model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=hashlib.sha256(raw).hexdigest(),variables=n,clauses=len(clauses),values=a))
 print('Externally reviewed original-equivalent selected numeric type:',len(ts),'terms',n,'vars',len(clauses),'clauses; paper proof review only')
 run(out,D/'reviewed_native618_manifest.json')
if __name__=='__main__':main()
