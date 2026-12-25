"""Extend exact combined597 stage by four R598 conditional range/definition records.

No authentication status is promoted. The extension tests the actual selected
missing premises; it does not establish any whole-stage or endpoint theorem.
"""
import json
from pathlib import Path
from encoder597 import encode,dimacs,load_bases,digest
from solve602 import parse,solve,check
from check602 import run,canon
from hashlib import sha256
D=Path(__file__).resolve().parent
def load(s):return json.loads((D/s).read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)+'\n')
old=load('combined597_manifest.json');reg=load('combined597_review.json');prev=load('combined597_stage/stage.json');raw=load('native598.json')
ids={'R598.hi','R598.lo','R598.bit.range.hi','R598.bit.range.lo'}
new=[r for r in raw['records'] if r['id'] in ids]
assert len(new)==4
for r in new:
 assert r['provenance']['status']=='conditional'
 reg['entries'].append(dict(id=r['id'],note='Exact R598 proposed schema and substitution; native definition proof still conditional, not authenticated.',reviewer='Root610 conditional literal scope audit',status='conditional',record_sha256=digest(r)))
old['records'].extend(new)
write(D/'range610_manifest.json',old);write(D/'range610_review.json',reg)
bases=load_bases([D/'arithmetic596_basis.json',D/'native598_proposed_basis.json'])
s=encode(old,reg,prev,True,bases)
out=D/'range610_stage';out.mkdir(exist_ok=True)
write(out/'stage.json',s);(out/'stage.cnf').write_text(dimacs(s))
raw,n,C=parse(out/'stage.cnf');a=solve(n,C)
assert a is not None
check(n,C,a);write(out/'root602_model.json',dict(schema='literal-sat-witness-v1',dimacs_sha256=sha256(raw).hexdigest(),variables=n,clauses=len(C),values=a))
print('Conditional extension:',len(s['terms']),'terms',n,'variables',len(C),'clauses')
run(out,D/'range610_manifest.json')
eq={tuple(sorted(map(canon,v['terms']))):a[v['id']-1] for v in s['variables'] if v['kind']=='equality'}
zero={'const':'0'};one={'fun':'S','args':[zero]};c={'const':'c'}
for fn in ('FirstAppendHi598','FirstAppendLo598'):
 t={'fun':fn,'args':[c]}
 assert eq[tuple(sorted(map(canon,[t,zero])))] and not eq[tuple(sorted(map(canon,[t,one])))]
print('Actual conditional restored-range stage: both first-append terms equal0 and unequal1 in decoded satisfying assignment')
