"""Independently audit selected formed-numeric stage, retaining conditional type status.
No import of numeric618, no acceptance of original-equivalence by signature alone.
"""
from pathlib import Path
from collections import Counter
import json
from basis601 import basis,con,op,eq,neg
from formation609 import schemas
from provenance601 import require,formula,term,substitute,digest
from stage609 import audit
D=Path(__file__).parent
def load(n):return json.loads((D/n).read_text())
lib=load('stream606_library.json');sig,fs=schemas(lib)
formation=load('stream606_formation_basis.json')
require(sig==formation['signature'],'stream signature mismatch')
require(set(fs)==set(formation['schemas']),'stream source schema set mismatch')
for k,(ps,f) in fs.items():require(ps==formation['schemas'][k]['vars'] and f==formation['schemas'][k]['formula'],'stream source matrix discrepancy')
asources={k:(s['vars'],s['formula']) for k,s in basis()['schemas'].items()}
sources={**asources,**fs}
manifest=load('numeric618_manifest.json');reviews=load('numeric618_review.json')
reg={r['id']:r for r in reviews['entries']}
require(len(reg)==len(reviews['entries'])==len(manifest['records']),'review census')
c=con('c');one=op('S',con('0'));two=op('S',one)
expected_types={
 'R618.valid.numeric':('type_valid',eq(op('ValidShort606',c),one)),
 'R618.exclude.empty.numeric':('type_exclusion',neg(eq(op('Wshort606',c,two),one))),
 'R618.exclude.T.numeric':('type_exclusion',neg(eq(op('Wshort606',c,op('T598',c)),one)))}
seen=set();counts=Counter()
for r in manifest['records']:
 rid=r['id'];kind=r['kind'];p=r['provenance'];status=p['status']
 require(rid not in seen,'duplicate record');seen.add(rid)
 formula(r['formula'],sig)
 require(reg[rid]['record_sha256']==digest(r) and reg[rid]['status']==status,'record review digest/status')
 if kind=='pv_instance':
    require(status=='reviewed','pv source record status')
    ps,f=sources[p['schema_id']];s=p['substitution']
    require(set(ps)==set(s),'ground substitution domain')
    for t in s.values():term(t,sig)
    require(substitute(f,s)==r['formula'],'literal source substitution')
    if p['schema_id'] in fs:
      require(p['formation_basis_sha256']==digest(formation),'formation basis binding')
      require(p['formation_code']==formation['schemas'][p['schema_id']]['formation_code'],'formation code binding')
    counts['actual_source_roots']+=1
 else:
    require(rid in expected_types and expected_types[rid]==(kind,r['formula']),'wrong numeric type shape')
    require(status=='conditional' and p['type_convention']=='formed_Wshort606_numeric','numeric type must remain conditional')
    require(p['equivalence_obligation']=='Wshort606↔original Wrun and ValidShort606↔original Valid','missing original-equivalence obligation')
    require(p['formation_basis_sha256']==digest(formation),'formation binding')
    counts['conditional_type_roots']+=1
require(set(expected_types)<=seen,'missing typed record')
require(counts=={'actual_source_roots':17,'conditional_type_roots':3},'unexpected selected stage composition')
stage=load('numeric618_stage/stage.json')
require(stage['review_registry_sha256']==digest(reviews),'registry stage binding')
print(dict(counts))
print(audit(manifest,stage,load('arithmetic597_stage/stage.json')))
