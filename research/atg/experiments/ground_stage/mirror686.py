#!/usr/bin/env python3
"""Actual distinct Def2.2 mirror recursions and open PIND matrix instances."""
from pathlib import Path
import json
from formation604 import formation,term_check,eq,subst,var as v,fn as f,const as c
P=Path(__file__).resolve().parent
lib=json.loads((P/'stream606_library.json').read_text())
roots=[d for d in lib['symbols'] if d['kind']=='rec']
assert len(roots)==12
Z=c('0');O=f('S',Z);T=f('S',O)
def num(x):
    if x==0:return Z
    t=f('mul',T,num(x//2))
    return f('S',t) if x%2 else t
K=3
tag=1
records=[]
for d in roots:
    ps=d['params'];xs=list(map(v,ps));dummy='mirrorDummy686'
    assert dummy not in ps
    for j in range(K):
        name=f"{d['name']}Mirror686_{j+1}"
        cons={}
        for field,suffix,extra in [('g','G',[]),('h0','H0',['y','z']),('h1','H1',['y','z']),('bound','B',['y'])]:
            n=name+suffix
            wrapperps=ps+[dummy]+extra
            body=f('add',f(d[field],*xs,*map(v,extra)),f('mul',f('mul',v(dummy),num(tag)),Z))
            tag+=1
            lib['symbols'].append({'name':n,'kind':'term','params':wrapperps,'body':body})
            cons[field]=n
        lib['symbols'].append({'name':name,'kind':'rec','params':ps+[dummy],**cons})
        phi=eq(f(d['name'],*xs,v('y')),f(name,*xs,Z,v('y')))
        s={p:v(p) for p in ps}
        records.append({'root_rec':d['name'],'mirror_rec':name,'parameters':ps,'induction_variable':'y',
          'matrix':phi,
          'base':subst(phi,{**s,'y':Z}),
          'parent_matrix':subst(phi,{**s,'y':f('msp',v('y'),O)}),
          'schema':'open-PIND on y; universally close parameters; (base AND forall y (parent_matrix -> matrix)) -> forall y matrix',
          'provenance':'literal instance of open PIND schema, NOT an asserted unconditional equality theorem or ground root'})
basis=formation(lib)
for r in records:
    for key in ['matrix','base','parent_matrix']:
        for t in r[key]['eq']:
            term_check(t,set(r['parameters'])|{'y'},basis['signature'])
assert len(records)==36 and len(set(basis['formation_codes'][r['mirror_rec']] for r in records))==36
new={k:s for k,s in basis['schemas'].items() if 'Mirror686' in k}
assert len(new)==36*8
(P/'mirror686_library.json').write_text(json.dumps(lib,indent=2)+'\n')
(P/'mirror686_schemas.json').write_text(json.dumps(new,indent=2)+'\n')
(P/'mirror686_pind_instances.json').write_text(json.dumps(records,indent=2)+'\n')
print('R686:',len(roots),'original actual recursions;',len(records),'distinct mirror recursions,',len(new),'literal formation schemas, 36 open PIND matrix substitutions checked.')
