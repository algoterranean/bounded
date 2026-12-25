#!/usr/bin/env python3
"""Exact two missing finder-bound projection instances, preserving all old IDs."""
import gzip,json,hashlib
from pathlib import Path
from formation604 import subst
from encoder597 import canon,digest,validate_manifest,validate_registry,load_bases
from solve602 import parse
P=Path(__file__).resolve().parent
def read(n):return json.loads((P/n).read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
with gzip.open(P/'u702_prefix_stage.json.gz','rt') as g:S=json.load(g)
M=read('u702_prefix_encoded_manifest.json');reg=read('u702_prefix_encoded_review.json')
B=read('finder694_basis.json')
sid='J06.formation.Finder694ParserB.def';sc=B['schemas'][sid]
oldrecords=len(M['records']);new=[]
for key in ('parser','stream'):
 src=next(r for r in M['records'] if r['id']==f'R694.{key}.finder.bound')
 sigma=src['provenance']['substitution']
 assert set(sigma)==set(sc['vars'])
 mat=subst(sc['formula'],sigma);terms=sorted(mat['eq'],key=canon)
 vars_found=[v['id'] for v in S['variables'] if v['kind']=='equality' and v['terms']==terms]
 assert vars_found==[{'parser':1045,'stream':2830}[key]]
 r=dict(id='R710.boundproj.'+key,kind='pv_instance',formula=mat,provenance=dict(source=sc['source'],citation=sc['citation'],status='conditional',schema_id=sid,substitution=sigma,formation_code=sc['formation_code'],scope='Exact literal prior-only helper definition; no new theorem proof.'))
 M['records'].append(r);reg['entries'].append(dict(id=r['id'],record_sha256=digest(r),status='conditional',reviewer='R710 exact formation ground substitution; independent review pending',note='One actual equality unit root, all terms and equality variable previously present.'))
 prov=dict(kind='root',record_id=r['id'],record_kind=r['kind'],record_sha256=digest(r))
 new.append(dict(id=len(S['clauses'])+len(new)+1,key=canon(prov),lits=vars_found,provenance=prov))
validate_manifest(dict(schema=M['schema'],records=[r for r in M['records'] if r['kind']=='pv_instance']),load_bases([P/'arithmetic596_basis.json',P/'finder694_basis.json']))
assert validate_registry(M['records'],reg,True)=='conditional'
raw,n,cs=parse(P/'u702_prefix_stage.cnf')
assert len(cs)==len(S['clauses'])==256355 and n==3360
assert all(tuple(a['lits'])==b for a,b in zip(S['clauses'],cs))
D=P/'r710_target32';D.mkdir(exist_ok=True)
# Literal equality roots already have variables; E597 build would append
# exactly these two root unit clauses, with no new terms or metadata gates.
out=(f'p cnf {n} {len(cs)+2}\n'.encode()+raw.split(b'\n',1)[1]+b''.join(f"{r['lits'][0]} 0\n".encode() for r in new))
(D/'stage.cnf').write_bytes(out)
write(D/'manifest.json',M);write(D/'review.json',reg)
write(D/'delta_clauses.json',new)
write(D/'delta_manifest.json',dict(schema='R710-E597-incremental-delta-v1',authentication='conditional',parent_metadata='u702_prefix_stage.json.gz',parent_dimacs_sha256=hashlib.sha256(raw).hexdigest(),old_clause_count=len(cs),new_clause_count=2,records=[dict(id=r['id'],sha256=digest(r)) for r in M['records']],terms=S['terms'],variables=S['variables'],manifest_sha256=digest(M),review_registry_sha256=digest(reg),dimacs_sha256=hashlib.sha256(out).hexdigest(),scope='Exact actual equality-root addition; existing terms, variables, clauses and IDs unchanged.'))
print('R710 targeted32: existing equality IDs',*[x['lits'][0] for x in new], 'new literal clauses',*[x['id'] for x in new])
