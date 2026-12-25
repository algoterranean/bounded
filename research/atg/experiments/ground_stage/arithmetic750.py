#!/usr/bin/env python3
"""Fresh R750 branch: actual existing stage89 + recovered, genuine L740 paper roots.
Not the lost old stage94 or a same-byte restoration; all new roots conditional.
"""
from compact750 import *
from formation604 import var,fn,eq,le,neg,imp,AND,ZERO,ONE,TWO
from encoder597 import validate_manifest,load_bases
from h702 import H
from copy import deepcopy
P=Path(__file__).resolve().parent
x=var('x');y=var('y')
def S(a):return fn('S',a)
def L(a):return fn('len',a)
def add(a,b):return fn('add',a,b)
def mul(a,b):return fn('mul',a,b)
def num(k):
 if k==0:return ZERO
 if k==1:return ONE
 if k==2:return TWO
 a=mul(TWO,num(k//2));return S(a) if k%2 else a
def V(a):return eq(fn('ValidShort606',a),ONE)
def Q(a):return fn('Q606',a)
def Prefix(a):return fn('Prefix606',a)
def Raw(a):return fn('RawLen606',a)
def lt(a,b):return AND(le(a,b),neg(eq(a,b)))
M=load(P/'r734_stage89_symbolic/manifest.json');R=load(P/'r734_stage89_symbolic/review.json')
g=load(P/'g735_target86/manifest.json')['records'][-1];gg=load(P/'g735_target86/review.json')['entries'][-1]
validate_manifest(dict(schema=M['schema'],records=[g]),load_bases([P/'u702_fair5_source_basis.json']))
M['records'].append(g);R['entries'].append(gg)
def append(id,src,sigma,scope):
 p=dict(status='conditional',source='Authentic recovered L740 paper theorem or exact L692 H matrix, not a machine-proof authenticated root.',citation='results/L/cycle740.md; CYCLE_747_RECOVERY.md',schema_formula=src,substitution=sigma,scope=scope)
 from formation604 import subst
 f=subst(src,sigma)
 rec=dict(id='R750.'+id,kind='pv_instance',formula=f,provenance=p)
 validate_manifest(dict(schema=M['schema'],records=[rec]))
 M['records'].append(rec);R['entries'].append(dict(id=rec['id'],record_sha256=digest(rec),status='conditional',reviewer='R750 exact structural substitution of explicit recovered paper theorem',note='No proof-status promotion.'))
small=AND(neg(eq(x,ZERO)),neg(eq(x,ONE)),neg(eq(x,TWO)))
s0={'x':C}
append('valid_small',imp(V(x),small),s0,'L740.valid_small')
append('length_weak',le(L(x),x),s0,'L740.length_weak')
append('length_strict',imp(lt(TWO,x),lt(L(x),x)),s0,'L740.length_strict')
append('length_neq_large',imp(small,neg(eq(x,L(x)))),s0,'L740.len_neq_large')
append('valid_minlen',imp(V(x),le(num(507),L(x))),s0,'L740.valid_minlen')
append('valid_q_positive',imp(V(x),lt(ZERO,Q(x))),s0,'Reviewed actual valid parser positive header')
append('valid_q_prefix',imp(V(x),eq(Q(x),Prefix(x))),s0,'Reviewed actual valid parser equality q=Prefix')
append('valid_raw_length',imp(V(x),eq(Raw(x),add(S(Q(x)),mul(mul(num(36),Q(x)),add(L(S(Q(x))),num(12)))))),s0,'L740 exact raw marked native header computation')
append('valid_length_raw',imp(V(x),eq(L(x),S(Raw(x)))),s0,'Reviewed actual valid nonzero e and saturation predecessor')
append('length_antisymmetric',H['H702.le_antisym']['formula'],{'x':C,'y':L(C)},'Actual H instantiated at c, len(c)')
assert validate_registry(M['records'],R,True)=='conditional'
p=Compact(M['records']);p.compile()
a=solve(p.n,p.cs);assert a is not None
r=p.validate_quotient(a);k=canon(C);kl=canon(L(C));assert r['labels'][k]!=r['labels'][kl]
o=P/'r750_compact';o.mkdir(exist_ok=True)
(o/'fresh_arithmetic_manifest.json').write_text(canon(M)+'\n')
(o/'fresh_arithmetic_review.json').write_text(canon(R)+'\n')
h=save('fresh_arithmetic',p,a,r,M)
print('FRESH BRANCH',len(M['records']),'roots',len(p.ts),'terms',p.n,len(p.cs),'E597 counts',check_e597_formula(None,M,p),'classes',r['classes'],'manifest',digest(M),'compact SHA',h)
print('c != len(c) verified; prior stage88 has c=len(c) and valid root, hence cannot lift anchored; fresh repaired model only.')
