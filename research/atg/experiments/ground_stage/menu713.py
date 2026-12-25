#!/usr/bin/env python3
"""Actual Def2.2 unit-CNF term with dense assignment width |e|.
Finite standard controls, no PV proof of Good asserted."""
import json
from enumerate702 import U, P, write
from formation604 import fn as f,var as v,const as c,ZERO as Z,ONE as O
import check_stream606 as ref
u=U()
def numeral(n):
    if n==0:return Z
    if n==1:return O
    q=f('mul',f('S',O),numeral(n//2))
    return f('S',q) if n%2 else q
def add(a,b):return f('add',a,b)
def mul(a,b):return f('mul',a,b)
def sm(a,b):return f('smash',a,b)
e,y,z=map(v,('e','y','z'))
g=u.term([],Z)
h=u.term(['y','z'],add(mul(numeral(8),z),O))
b=u.term(['y'],sm(y,numeral(7)))
r=u.add(dict(kind='rec',params=[],g=g,h0=h,h1=h,bound=b))
# R_j = 1+8+...+8^(j-1), U=2^j, P=8^j, N=2^(3j+12).
U2=sm(e,O)
P8=sm(e,numeral(7))
N=mul(numeral(4096),P8)
F=add(numeral(16),mul(numeral(64),add(f(r,e),mul(numeral(37),P8))))
N2=mul(numeral(2),mul(N,N))
ans=f('msp',U2,O)
marked=add(add(f('Pred606',N),mul(mul(numeral(2),N),F)),mul(N2,add(ans,U2)))
t=u.term(['e'],f('If606',f('Not606',e),numeral(2),marked))
u.exclude(f(t,c('c')))
# Standard exact recurrence evaluator verifies guard for each visited input.
ref.DEFS.update({d['name']:d for d in u.lib['symbols']})
for e0 in range(65):
    j=e0.bit_length(); raw=ref.cnf([[j]]) if j else ''; a='0'*(j-1)+'1' if j else ''
    q=ref.ev(t,e0)
    assert ref.V(raw,a) and q==ref.mark(ref.pair(raw,a))
    assert ref.ev(r,e0)==sum(8**i for i in range(j))
u.verify()
write('menu713_library.json',u.lib)
write('menu713_source_basis.json',dict(schema='pv-ground-provenance-v1',signature=u.b['signature'],schemas=u.schemas))
write('menu713_exclusion.json',u.man['records'][-1])
print('Z713 actual formed unit-width term',t,'rec',r,';',len(u.lib['symbols']),'symbols;',len(u.schemas),'schemas; 65 exact guarded reference controls')
