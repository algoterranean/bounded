"""Exact numeric Wshort type interface, initially conditional on internal equivalence.

Does NOT promote an original relation-named type or accept arbitrary alternate
predicates; binds the actual formed Wshort606/ValidShort606/T598 library. The
actual step from these formed functions to original Wrun/Valid is separate.
"""
from pathlib import Path
import json
from encoder597 import Encoder,validate_manifest,validate_registry,formula,load_bases,digest,dimacs,SCHEMA,OUTPUT
from formation604 import subst
from solve602 import parse,solve,check
from check602 import run
from hashlib import sha256
D=Path(__file__).resolve().parent
def load(s):return json.loads((D/s).read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)+'\n')
c={'const':'c'};z={'const':'0'}
def fun(f,*a):return {'fun':f,'args':list(a)}
one=fun('S',z);two=fun('S',one);T=fun('T598',c)
def eq(a,b):return {'eq':[a,b]}
def not_(a):return {'not':a}
def validate_numeric_types(rs,signature):
 for r in rs:
  assert r['kind'] in ('type_valid','type_exclusion')
  p=r['provenance']
  assert p['status']=='conditional' and p['type_convention']=='formed_Wshort606_numeric'
  assert p['equivalence_obligation']=='Wshort606↔original Wrun and ValidShort606↔original Valid'
  f=r['formula'];formula(f)
  if r['kind']=='type_valid':assert f==eq(fun('ValidShort606',c),one)
  else:
   assert set(f)=={'not'} and set(f['not'])=={'eq'}
   a,b=f['not']['eq'];assert b==one and a.get('fun')=='Wshort606' and len(a['args'])==2 and a['args'][0]==c
   t=a['args'][1]
   # This selected stage limits t to actual formed T598(c) and numeral2.
   assert t in (T,two)
 for f,n in [('ValidShort606',1),('Wshort606',2),('T598',1)]:assert signature['fun'].get(f)==n
def main():
 m=load('arithmetic596.json');reg=load('arithmetic596_review.json');prior=load('arithmetic597_stage/stage.json')
 B=load('stream606_formation_basis.json');lib=load('stream606_library.json')
 # Formation syntax is separately checked by L604/Z609; exact digests here bind the chosen library.
 from formation604 import formation
 assert formation(lib)==B
 sources=[
 ('R618.valid.def','J06.formation.ValidShort606.def',{'x':c}),
 ('R618.wempty.def','J06.formation.Wshort606.def',{'e':c,'p':two}),
 ('R618.finalempty.def','J06.formation.Final606.def',{'e':c,'p':two}),
 ]
 for rid,sid,sigma in sources:
  sc=B['schemas'][sid]
  rec=dict(id=rid,kind='pv_instance',formula=subst(sc['formula'],sigma),provenance=dict(source=sc['source'],citation=sc['citation'],status='reviewed',schema_id=sid,substitution=sigma,formation_code=sc['formation_code'],formation_basis_sha256=digest(B),scope='Actual checked formation axiom ONLY, no native behavioral equivalence.'))
  m['records'].append(rec)
  reg['entries'].append(dict(id=rid,record_sha256=digest(rec),status='reviewed',reviewer='Root618 exact formation reproduction (Z609 independent source-rule review)',note='Reviewed literal substitution; actual guarded defining matrix only, not native correctness.'))
 bases=load_bases([D/'arithmetic596_basis.json',D/'stream606_formation_basis.json'])
 validate_manifest(m,bases)
 type_rs=[]
 for rid,kind,f in [('R618.valid.numeric','type_valid',eq(fun('ValidShort606',c),one)),('R618.exclude.empty.numeric','type_exclusion',not_(eq(fun('Wshort606',c,two),one))),('R618.exclude.T.numeric','type_exclusion',not_(eq(fun('Wshort606',c,T),one)))]:
  p=dict(source='PI203 direct type syntax; actual R606 stream606 formed numeric functions; D608 paper equivalence obligations',citation='results/R/cycle606.md; results/D/cycle608.md; CYCLE_612_HANDOFF.md',status='conditional',type_convention='formed_Wshort606_numeric',equivalence_obligation='Wshort606↔original Wrun and ValidShort606↔original Valid',formation_basis_sha256=digest(B))
  rec=dict(id=rid,kind=kind,formula=f,provenance=p);type_rs.append(rec)
  reg['entries'].append(dict(id=rid,record_sha256=digest(rec),status='conditional',reviewer='Root618 exact formed numeric type shape only',note='Original-equivalent theorem pending; never an authenticated original bad-type record.'))
 validate_numeric_types(type_rs,B['signature'])
 m['records'].extend(type_rs)
 status=validate_registry(m['records'],reg,True);assert status=='conditional'
 vs,cs,ts=Encoder(m['records'],prior).build()
 s=dict(schema=OUTPUT,authentication=status,authentication_caveat='Numeric actual formed Wshort606 type remains conditional pending proof of internal original Wrun/Valid equivalence. Source formation reviewed separately.',manifest_sha256=digest(m),review_registry_sha256=digest(reg),records=[dict(id=r['id'],sha256=digest(r)) for r in m['records']],terms=ts,variables=vs,clauses=cs)
 out=D/'numeric618_stage';out.mkdir(exist_ok=True)
 write(D/'numeric618_manifest.json',m);write(D/'numeric618_review.json',reg)
 write(out/'stage.json',s);(out/'stage.cnf').write_text(dimacs(s))
 raw,n,C=parse(out/'stage.cnf');a=solve(n,C);assert a is not None;check(n,C,a)
 write(out/'root602_model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=sha256(raw).hexdigest(),variables=n,clauses=len(C),values=a))
 print('Actual formed numeric Wshort conditional type:',len(ts),'terms',n,'vars',len(C),'clauses')
 run(out,D/'numeric618_manifest.json')
if __name__=='__main__':main()
