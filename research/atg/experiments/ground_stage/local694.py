#!/usr/bin/env python3
"""Replay parser finder local implication using literal stage clause IDs."""
import json
from pathlib import Path
from encoder597 import canon
P=Path(__file__).resolve().parent
M=json.load(open(P/'finder694_parser_manifest.json'))
s=json.load(open(P/'finder694_parser_stage/stage.json'))
F={r['id']:r['formula'] for r in M['records']}
ids=['R694.parser.finder','R694.parser.base','R694.parser.step']
a=F[ids[0]]['implies'][0]['and'][1]['not']
b=next(v['id'] for v in s['variables'] if v['kind']=='equality' and v['terms']==sorted(a['eq'],key=canon))
keys=set()
def visit(f):
    keys.add(canon(f))
    if 'not' in f: visit(f['not'])
    for k in ('and','or','implies','iff'):
        for t in f.get(k,[]):visit(t)
for i in ids:visit(F[i])
clauses=[r for r in s['clauses'] if (r['provenance']['kind']=='root' and r['provenance']['record_id'] in ids) or (r['provenance']['kind']=='definition' and canon(r['provenance']['formula']) in keys)]
# Reverse-unit-propagation proof under assumption conclusion false.
true={-b}; log=[]
while True:
    progress=False
    for c in clauses:
        lits=c['lits']
        if any(l in true for l in lits):continue
        rem=[l for l in lits if -l not in true]
        if not rem:
            log.append(dict(clause_id=c['id'],conflict=True));break
        if len(rem)==1:
            true.add(rem[0]);log.append(dict(clause_id=c['id'],unit=rem[0]));progress=True
    else:
        assert progress,'no local contradiction'
        continue
    break
# Replay every recorded step independently using actual clause IDs.
V={-b}; D={c['id']:c['lits'] for c in clauses}
for L in log:
    lits=D[L['clause_id']]
    assert not any(l in V for l in lits)
    rem=[l for l in lits if -l not in V]
    if 'unit' in L:assert rem==[L['unit']];V.add(L['unit'])
    else:assert not rem
assert log[-1]['conflict']
out=dict(stage='finder694_parser_stage/stage.json',conclusion_formula=a,conclusion_literal=b,assumption=-b,proof=log,scope='Local unit propagation under assumption; conditional paper-root provenance; not whole-stage UNSAT.')
(P/'finder694_parser_rup.json').write_text(json.dumps(out,indent=2)+'\n')
print('R694 parser conclusion literal',b,'forced by',len(log),'unit/conflict steps using only actual named roots and gate clauses.')
