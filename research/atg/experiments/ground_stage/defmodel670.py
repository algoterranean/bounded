#!/usr/bin/env python3
"""Audit actual source dependencies for the R670 defining-only countermodel.
This checks literal formation/recurrence AST, not semantic model existence.
"""
from pathlib import Path
import json
from formation604 import formation
P=Path(__file__).resolve().parent
lib=json.loads((P/'stream606_library.json').read_text())
fs={d['name']:d for d in lib['symbols']}
def refs(x):
    if isinstance(x,dict):
        h={x['fun']} if 'fun' in x else {x['const']} if 'const' in x else set()
        return h|set().union(*(refs(v) for v in x.values()))
    if isinstance(x,list):return set().union(*(refs(t) for t in x))
    return set()
def deps(d):
    return refs(d['body']) if d['kind']=='term' else {d[k] for k in ('g','h0','h1','bound')}
seen={'CnfRec606'}
dsc=[]
for d in lib['symbols']:
    if d['name']=='CnfRec606': continue
    if seen&deps(d):
        dsc.append((d['name'],d['kind']))
        seen.add(d['name'])
assert dsc==[(x,'term') for x in ['CnfFinal606','Verify606','Good606','Success606','Wshort606']]
assert fs['CnfRec606']['params']==['e','p','raw','n','ans','al']
assert fs['CnfRec606']['h0']==fs['CnfRec606']['h1']
h=fs[fs['CnfRec606']['h0']]['body']
assert h['fun']=='If606'
test,active,freeze=h['args']
assert freeze=={'var':'z'}
# Literal guard 3*len(y)+2 < n; names/ordering follow exact generated AST.
assert test['fun']=='Lt606' and test['args'][1]=={'var':'n'}
from formation604 import fn as f,var as v,const as c
O=f('S',c('0'));T=f('S',O);TH=f('S',f('mul',T,O))
assert test['args'][0]==f('add',f('mul',TH,f('len',v('y'))),T)
assert fs['CnfFinal606']['body']['fun']=='CnfRec606'
assert fs['CnfFinal606']['body']['args'][-1]==f('WorkClock606',v('e'),v('p'))
basis=formation(lib)
assert len(lib['symbols'])==119 and len(basis['schemas'])==155
print('R670: 119 actual symbols, 155 schemas; 5 composition-only descendants; exact frozen parser branch verified.')
