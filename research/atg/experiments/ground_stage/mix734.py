#!/usr/bin/env python3
"""Actual prior-formed all-variable tautological CNF term and selected exclusions."""
from pathlib import Path
import json,copy
from formation604 import formation,digest,fn as f,var as v,const as c,ZERO as Z,ONE as O,TWO as T,subst,eq,neg
from encoder597 import canon,validate_manifest,validate_registry
from check_stream606 import mark,unmark
from checks import cnf,pair,V
P=Path(__file__).resolve().parent
def read(n):return json.loads((P/n).read_text())
def write(n,x):(P/n).write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
lib=copy.deepcopy(read('u702_fair5_library.json'))
oldnames={d['name']:d for d in lib['symbols']}
for d in read('menu713_library.json')['symbols']:
 if d['name'] in oldnames:assert oldnames[d['name']]==d
 else:lib['symbols'].append(d);oldnames[d['name']]=d
basis=formation(lib)
def add(d):
 global basis
 codes=basis['formation_codes']
 def shape(t,ix):
  if 'var'in t:return ['arg',ix[t['var']]]
  if 'const'in t:return ['sym',codes[t['const']],[]]
  return ['sym',codes[t['fun']],[shape(a,ix) for a in t['args']]]
 if d['kind']=='term':code=digest(['term',len(d['params']),shape(d['body'],{x:i for i,x in enumerate(d['params'])})])
 else:code=digest(['rec',len(d['params'])]+[codes[d[k]] for k in ('g','h0','h1','bound')])
 for n,k in codes.items():
  if k==code:return n
 lib['symbols'].append(d);basis=formation(lib);return d['name']
def term(n,ps,body):return add(dict(name=n,kind='term',params=ps,body=body))
def num(n):
 if n==0:return Z
 if n==1:return O
 a=f('mul',T,num(n//2));return f('S',a) if n%2 else a
def plus(*xs):
 a=Z
 for x in xs:a=f('add',a,x)
 return a
def mul(a,b):return f('mul',a,b)
def sq(a):return mul(a,a)
x,y,z=map(v,('x','y','z'))
stroke='u702_11efb0324e5ab2b9dc884098b31db927a95e68871c23069ce9be7e2e0df8d7bc'
assert stroke in basis['signature']['fun']
B=term('Mix734B',['x'],f('smash',f('smash',plus(x,num(255)),plus(x,num(255))),num(1<<63)))
n=term('Mix734N',['x'],plus(mul(num(3),sq(f('len',x))),mul(num(21),f('len',x))))
P8=f('smash',x,num(7));R=f(stroke,x)
clause=term('Mix734Clause',['x'],plus(num(16),mul(num(64),R),mul(num(3392),P8),mul(num(4096),mul(P8,R)),mul(num(151552),sq(P8))))
g=term('Mix734G',['x'],Z)
b=term('Mix734RecB',['x','y'],f(B,x))
oldn=f(n,y);odd=f('S',mul(T,y))
pw=lambda k:f('PowRec606',k,f(B,x),f(B,x))
h=term('Mix734H',['x','y','z'],f('Cap606',plus(z,mul(f(clause,odd),pw(oldn))),f(B,x)))
rr=add(dict(name='Mix734Raw',kind='rec',params=['x'],g=g,h0=h,h1=h,bound=b))
raw=f(rr,x,x);nval=f(n,x)
marked=term('Mix734Marked',['x'],plus(f('Pred606',pw(nval)),mul(raw,pw(f('S',nval))),pw(plus(mul(T,nval),O,f('len',x)))))
mix=term('Mix734',['x'],f('If606',f('Not606',x),T,f(marked,x)))
assert mix=='Mix734'
for x0 in range(65):
 j=x0.bit_length();F=0
 for i in range(1,j+1):
  R0=((1<<(3*i))-1)//7;P0=1<<(3*i)
  c0=16+64*R0+3392*P0+4096*P0*R0+151552*P0*P0
  assert unmark((1<<(6*i+18))+c0)==cnf([[i,-i]])
  F+=c0<<(3*(i-1)**2+21*(i-1))
 n0=3*j*j+21*j;v0=2 if j==0 else (1<<n0)-1+(F<<(n0+1))+(1<<(2*n0+1+j))
 raw=cnf([[i,-i] for i in range(1,j+1)]);a0='0'*j
 assert v0==mark(pair(raw,a0)) and V(raw,a0)
write('mix734_library.json',lib);write('mix734_basis.json',basis)
D=P/'g719_target85'
M=json.loads((D/'manifest.json').read_text());reg=json.loads((D/'review.json').read_text())
unit=read('menu713_exclusion.json')['formula']['not']['eq'][0]['args'][1]
cc=c('c');mt=f(mix,cc)
assert unit['fun'] in basis['signature']['fun']
for rid,t in [('R734.exclude.unit713',unit),('R734.exclude.mix734',mt)]:
 r=dict(id=rid,kind='type_exclusion',formula=neg(eq(f('Wshort606',cc,t),O)),provenance=dict(source='Actual formed unary term over c; PI203 exclusion under C618 paper equivalence',citation='results/Z/cycle713.md; results/R/cycle734.md; NATIVE_EQUIVALENCE_618.md',status='conditional',type_convention='formed_Wshort606_numeric'))
 M['records'].append(r);reg['entries'].append(dict(id=rid,record_sha256=digest(r),status='conditional',reviewer='R734 actual formation/type syntax; independent registration pending',note='No new source correctness theorem.'))
write('mix734_stage87_manifest.json',M);write('mix734_stage87_review.json',reg)
for rid,t in [('R734.def.unit713',unit),('R734.def.mix734',mt)]:
 sid='J06.formation.'+t['fun']+'.def';sc=basis['schemas'][sid]
 sigma=dict(zip(sc['vars'],t['args']));formula=subst(sc['formula'],sigma);assert formula['eq'][0]==t
 r=dict(id=rid,kind='pv_instance',formula=formula,provenance=dict(source=sc['source'],citation=sc['citation'],schema_id=sid,substitution=sigma,formation_code=sc['formation_code'],status='conditional'))
 M['records'].append(r);reg['entries'].append(dict(id=rid,record_sha256=digest(r),status='conditional',reviewer='R734 exact literal formation substitution',note='Independent registration pending; no machine theorem claim.'))
write('mix734_stage89_manifest.json',M);write('mix734_stage89_review.json',reg)
allbasis={**read('u702_fair5_source_basis.json')['schemas'],**basis['schemas']}
for k in (87,89):
 m0=read(f'mix734_stage{k}_manifest.json');r0=read(f'mix734_stage{k}_review.json')
 validate_manifest(dict(schema=m0['schema'],records=[r for r in m0['records'] if r['kind']=='pv_instance']),allbasis)
 assert validate_registry(m0['records'],r0,True)=='conditional'
# additional ordered stage88 from original experiment
M['records']=M['records'][:87]+[M['records'][-1]]
ids={r['id'] for r in M['records']};reg['entries']=[r for r in reg['entries'] if r['id'] in ids]
write('mix734_stage88_manifest.json',M);write('mix734_stage88_review.json',reg)
print('R734 genuine mix term:',mix,'; actual symbols',len(lib['symbols']),'schemas',len(basis['schemas']),'; 65 exact standard packing/native verifier controls; selected stages 87,88,89')
