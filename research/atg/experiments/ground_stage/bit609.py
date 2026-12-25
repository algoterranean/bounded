"""Independent audit of E605 actual finite proof. No promotion of proof assumption.
Uses independently reconstructed source matrices, independent stage clause checker,
and independent RUP trace replay; E605 producer supplies only serialized clauses/
variables whose content is then checked against proof records and certificate hash.
"""
import json
from pathlib import Path
from copy import deepcopy
from basis601 import basis,var,con,op,eq,disj,conj,neg
from provenance601 import require,substitute,term,formula,digest
from formation609 import schemas
from stage609 import audit
import bit605
D=Path(__file__).resolve().parent
obj=json.loads((D/'bit605_certificate.json').read_text())
lib=json.loads((D/'formation604_library.json').read_text())
sig,fs=schemas(lib);bs=basis()['schemas']
source={**{i:(s['vars'],s['formula']) for i,s in bs.items()},**fs}
require(obj['fresh_generalization_constants']==['c','i605'],'fresh generalization list')
require('i605' not in sig['const'] and 'i605' not in sig['fun'] and 'i605' not in sig['rel'],'fresh i605')
sig=deepcopy(sig);sig['const'].append('i605') # allowed only in grounded proof context
records=obj['proof_records']
for r in records[:-1]:
    require(r['kind']=='pv_instance','unexpected proof premise')
    p=r['provenance'];vs,f=source[p['schema_id']];s=p['substitution']
    require(set(s)==set(vs),'proof substitution domain')
    for v in s.values():term(v,sig)
    formula(r['formula'],sig)
    require(substitute(f,s)==r['formula'],'bad literal source substitution')
x=con('c');i=con('i605');zero=con('0');one=op('S',zero)
b=op('Bit598',x,i);z=op('msp',x,i);u=op('msp',x,op('S',i))
goal=conj(disj(eq(b,zero),eq(b,one)),eq(z,op('add',op('mul',op('S',one),u),b)))
require(obj['goal']==goal,'wrong generalized theorem goal')
require(records[-1]['kind']=='proof_assumption' and records[-1]['formula']==neg(goal),'last record not discharged negated goal')
_,vs,cs,ts,_=bit605.proof_input()
require(obj['input_clause_sha256']==digest(cs) and obj['input_variable_sha256']==digest(vs),'certificate hash mismatch')
m={'schema':'proof-only','records':records}
s={'manifest_sha256':digest(m),'records':[{'id':r['id'],'sha256':digest(r)} for r in records], 'authentication':'proof-only','terms':ts,'variables':vs,'clauses':cs}
print('Independent input audit:',audit(m,s,proof_only=True))
clauses=[list(c['lits']) for c in cs]
for step in obj['steps']:
    new=step['clause'];ass={}
    for l in new:
        require(abs(l)<=len(vs) and l!=0,'new clause bad variable')
        require(abs(l) not in ass or ass[abs(l)]==(l<0),'contradictory assumptions')
        ass[abs(l)]=(l<0)
    def falsified(l):return abs(l) in ass and ass[abs(l)]!=(l>0)
    for l,idx in step['propagation']:
        require(1<=idx<=len(clauses),'RUP invalid reason index')
        c=clauses[idx-1]
        require(l in c and abs(l) not in ass,'RUP consequence not fresh literal in clause')
        require(all(falsified(k) for k in c if k!=l),'RUP reason not unit')
        ass[abs(l)]=(l>0)
    bad=step['conflict_clause_id']
    require(1<=bad<=len(clauses) and all(falsified(l) for l in clauses[bad-1]),'RUP conflict not falsified')
    clauses.append(new)
require(clauses[-1]==[],'no empty derived clause')
print('Actual source premise count',len(records)-1,'+ one discharged goal;',len(obj['steps']),'RUP additions;',sum(len(s['propagation']) for s in obj['steps']),'unit reasons. Fresh c and i605 generalized.')
