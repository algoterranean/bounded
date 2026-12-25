#!/usr/bin/env python3
"""Actual formation of PIND transition witnesses. Root correctness is a paper
PV theorem (not promoted by this syntax checker)."""
import json,copy
from pathlib import Path
from formation604 import formation,digest,fn,var,eq,neg,le,AND,imp,ZERO,ONE,TWO
P=Path(__file__).resolve().parent
lib=copy.deepcopy(json.loads((P/'stream606_library.json').read_text()))
def add(d):
    basis=formation(lib); codes=basis['formation_codes']
    def form(t,ix):
        if 'var' in t:return ['arg',ix[t['var']]]
        if 'const' in t:return ['sym',codes[t['const']],[]]
        return ['sym',codes[t['fun']],[form(a,ix) for a in t['args']]]
    if d['kind']=='term':
        code=digest(['term',len(d['params']),form(d['body'],{x:i for i,x in enumerate(d['params'])})])
    else:code=digest(['rec',len(d['params'])]+[codes[d[k]] for k in ('g','h0','h1','bound')])
    aliases=[n for n,c in codes.items() if c==code]
    if aliases:return aliases[0]
    lib['symbols'].append(d); formation(lib)
    return d['name']
def term(name,params,body):return add(dict(name=name,kind='term',params=params,body=body))
e,p,y,z=map(var,('e','p','y','z'))
ep=['e','p']; epy=ep+['y']; epyz=epy+['z']
g=term('Pind689G',ep,ZERO); b=term('Pind689B',epy,y)
P0=fn('CnfInit606',e,p,ZERO,ZERO,ZERO,ZERO)
A0=fn('Eq606',fn('CnfRec606',e,p,ZERO,ZERO,ZERO,ZERO,y),P0)
A1=fn('Not606',fn('Eq606',fn('CnfField606_0',e,p,fn('Stream606',e,p,y)),fn('Q606',e)))
for key,body in [('Parser',A0),('Stream',A1)]:
    a=term('Pind689'+key+'A',epy,body)
    def A(t):return fn(a,e,p,t)
    def child(bit):return fn('mul',TWO,y) if bit==0 else fn('S',fn('mul',TWO,y))
    h=[]
    for bit in range(2):
        x=child(bit)
        v=fn('If606',A(x),ZERO,fn('If606',A(y),x,z))
        h.append(term('Pind689'+key+'H'+str(bit),epyz,v))
    r=add(dict(name='Pind689'+key+'R',kind='rec',params=ep,g=g,h0=h[0],h1=h[1],bound=b))
    witness=fn(r,e,p,y)
    root=imp(AND(eq(A(ZERO),ONE),eq(A(y),ZERO)),AND(neg(eq(witness,ZERO)),le(witness,y),eq(A(fn('msp',witness,ONE)),ONE),eq(A(witness),ZERO)))
    print(key, 'A=',a,'R=',r,'formation_code=',formation(lib)['formation_codes'][r])
    print(json.dumps({'freevars':epy,'paper_root':root,'status':'paper theorem; not machine proof authenticated'},sort_keys=True,separators=(',',':')))
print('formed symbols:',len(lib['symbols']),'schemas:',len(formation(lib)['schemas']))
