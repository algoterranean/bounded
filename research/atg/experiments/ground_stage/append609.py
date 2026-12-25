"""Independently audit formed c-dependent append range proof and its six instances."""
import json,hashlib
from pathlib import Path
from provenance601 import require,digest,term,substitute,formula
from formation609 import schemas
from basis601 import con,var,op,eq,disj,conj,neg
from stage609 import audit
import bit609,append605
D=Path(__file__).parent
def load(n):return json.loads((D/n).read_text())
def sha(n):return hashlib.sha256((D/n).read_bytes()).hexdigest()
sig,ss=schemas(load('combined_formation604_605.json'))
x=var('x');i=var('i');zero=con('0');one=op('S',zero);two=op('S',one);c=con('c')
bit=op('Bit598',x,i)
def rng(t):return disj(eq(t,zero),eq(t,one))
ss['E605.Bit598.range']=(['x','i'],rng(bit))
ss['E605.Bit598.decomp']=(['x','i'],eq(op('msp',x,i),op('add',op('mul',two,op('msp',x,op('S',i))),bit)))
def check_records(rs,review=False):
 for r in rs:
    require(r['kind']=='pv_instance','bad premise kind')
    p=r['provenance'];vs,f=ss[p['schema_id']];s=p['substitution']
    require(set(s)==set(vs),'bad substitution domain')
    for t in s.values():term(t,sig)
    require(r['formula']==substitute(f,s),'bad ground formula')
    if p['schema_id'].startswith('E605.Bit598.'):
        require(p['proof_certificate_sha256']==sha('bit605_certificate.json'),'BIT certificate mismatch')
    if review:require(p['status']=='reviewed','not reviewed record')
obj=load('append605_certificate.json');rs=obj['records']
require(obj['fresh_generalization_constants']==['c'],'fresh list')
check_records(rs[:-1])
goal=conj(rng(op('FirstAppendHi604',c)),rng(op('FirstAppendLo604',c)))
require(obj['goal']==goal and rs[-1]['kind']=='proof_assumption' and rs[-1]['formula']==neg(goal),'bad discharged goal')
_,vs,cs,ts,_,_=append605.proof_input()
require(obj['input_clause_sha256']==digest(cs) and obj['input_variable_sha256']==digest(vs),'CNF certificate digests')
m={'schema':'proof-only','records':rs}
stage={'manifest_sha256':digest(m),'records':[{'id':r['id'],'sha256':digest(r)} for r in rs],'authentication':'proof-only','terms':ts,'variables':vs,'clauses':cs}
print('Independent append CNF:',audit(m,stage,proof_only=True))
clauses=[r['lits'] for r in cs]
for step in obj['steps']:
 ls=step['clause'];val={}
 for l in ls:
    require(0<abs(l)<=len(vs) and (abs(l) not in val or val[abs(l)]==(l<0)),'bad assumptions')
    val[abs(l)]=l<0
 def false(l):return abs(l) in val and val[abs(l)]!=(l>0)
 for l,j in step['propagation']:
    require(1<=j<=len(clauses),'bad reason index')
    require(l in clauses[j-1] and abs(l) not in val and all(false(k) for k in clauses[j-1] if k!=l),'invalid RUP reason')
    val[abs(l)]=l>0
 bad=step['conflict_clause_id']
 require(1<=bad<=len(clauses) and all(false(l) for l in clauses[bad-1]),'invalid RUP conflict')
 clauses.append(ls)
require(clauses[-1]==[],'empty clause not derived')
print('Append RUP:',len(obj['steps']),'steps',sum(len(s['propagation']) for s in obj['steps']),'reasons')
ss['E605.FirstAppend604.hi.range']=(['x'],rng(op('FirstAppendHi604',x)))
ss['E605.FirstAppend604.lo.range']=(['x'],rng(op('FirstAppendLo604',x)))
B=load('append605_theorem_basis.json');M=load('append605_ground_review_proposed.json')
require(sig==B['signature'] and set(ss)==set(B['schemas']),'scope mismatch')
for k,(ps,f) in ss.items():require(B['schemas'][k]['vars']==ps and B['schemas'][k]['formula']==f,'wrong source matrix '+k)
check_records(M['records'],True)
for r in M['records']:
 p=r['provenance'];k=p['schema_id']
 require(p['schema_sha256']==digest(B['schemas'][k]),'source hash mismatch')
 if k.startswith('E605.FirstAppend604.'):require(p['proof_certificate_sha256']==sha('append605_certificate.json'),'append certificate digest')
reg={'schema':'pv-ground-review-v1','entries':[{'id':r['id'],'record_sha256':digest(r),'status':'reviewed','reviewer':'Z609 independent formation/source/RUP audit','note':'Exact proved Bit range/decomposition or formed FirstAppend604 Boolean range. No header or native W correctness claimed.'} for r in M['records']]}
(D/'append605_ground_review609.json').write_text(json.dumps(reg,sort_keys=True,indent=2)+'\n')
print('Reviewed',len(M['records']),'formed offset/append theorem records')
