"""Review six actual E605 theorem/formation instances after independent proof audit."""
import json,hashlib
from pathlib import Path
from formation609 import schemas
from provenance601 import require,digest,substitute,term
from basis601 import var,con,op,eq,disj
import bit609 # runs independent full proof check
D=Path(__file__).parent
def load(n):return json.loads((D/n).read_text())
L=load('bit605_formation_library.json')
B=load('bit605_theorem_basis.json')
M=load('bit605_ground_review_proposed.json')
sig,ss=schemas(L)
require(sig==B['signature'],'signature mismatch')
x=var('x');i=var('i');zero=con('0');one=op('S',zero);two=op('S',one)
bit=op('Bit598',x,i);u=op('msp',x,op('S',i))
ss['E605.Bit598.range']=(['x','i'],disj(eq(bit,zero),eq(bit,one)))
ss['E605.Bit598.decomp']=(['x','i'],eq(op('msp',x,i),op('add',op('mul',two,u),bit)))
require(set(ss)==set(B['schemas']),'theorem source set mismatch')
for k,(vs,f) in ss.items():
    require(B['schemas'][k]['vars']==vs and B['schemas'][k]['formula']==f,'matrix differs')
sha=hashlib.sha256((D/'bit605_certificate.json').read_bytes()).hexdigest()
for r in M['records']:
    p=r['provenance'];k=p['schema_id'];vs,f=ss[k];s=p['substitution']
    require(r['kind']=='pv_instance' and p['status']=='reviewed','record status')
    require(set(s)==set(vs),'substitution domain')
    for t in s.values():term(t,sig)
    require(r['formula']==substitute(f,s),'wrong ground formula')
    require(p['schema_sha256']==digest(B['schemas'][k]),'schema digest')
    if k.startswith('E605.Bit598.'):
        require(p['proof_certificate_sha256']==sha==B['schemas'][k]['proof_certificate_sha256'],'certificate digest')
review={'schema':'pv-ground-review-v1','entries':[{'id':r['id'],'record_sha256':digest(r),'status':'reviewed','reviewer':'Z609 independent source/formation/RUP audit','note':'Actual source-formed Bit theorem conjunct (universal proof discharged and replayed) or exact formed parameterized Append helper definition; no actual Qprefix/Valid/Wrun correspondence claimed.'} for r in M['records']]}
(D/'bit605_ground_review609.json').write_text(json.dumps(review,sort_keys=True,indent=2)+'\n')
print('Reviewed',len(M['records']),'literal theorem/formation ground records')
