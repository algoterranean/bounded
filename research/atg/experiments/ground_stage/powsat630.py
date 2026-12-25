#!/usr/bin/env python3
"""R630 genuine binary-notation capped arithmetic formation and finite guard checks."""
from pathlib import Path
import json,sys
from formation604 import formation,var as v,fn as f,const as c
HERE=Path(__file__).resolve().parent
lib=json.loads((HERE/'stream606_library.json').read_text())
a=v('a');M=v('M');y=v('y');z=v('z');ONE=f('S',c('0'))
cap=lambda x:f('Cap606',x,M)
sq=cap(f('mul',z,z))
lib['symbols'] += [
 {'name':'PowSat630H0','kind':'term','params':['a','M','y','z'],'body':sq},
 {'name':'PowSat630H1','kind':'term','params':['a','M','y','z'],'body':cap(f('mul',a,sq))},
 {'name':'PowSat630','kind':'rec','params':['a','M'],'g':'PowRec606G','h0':'PowSat630H0','h1':'PowSat630H1','bound':'PowRec606B'},
 {'name':'ClockLE630','kind':'term','params':['a','d','tau'],'body':f('Eq606',f('PowSat630',a,v('tau'),v('d')),v('tau'))}
]
basis=formation(lib)
(HERE/'powsat630_library.json').write_text(json.dumps(lib,indent=2)+'\n')
# Retain exact new schemas, not duplicate huge basis in report.
new={k:v for k,v in basis['schemas'].items() if '630' in k}
(HERE/'powsat630_schemas.json').write_text(json.dumps(new,indent=2)+'\n')
def sat(a,d,M):
    p=min(M,1)
    for b in bin(d)[2:] if d else '':
        p=min(M,p*p)
        if b=='1':p=min(M,a*p)
        assert 0<=p<=M
    return p
cnt=0
for a in range(0,8):
 for d in range(13):
  for M in range(0,17):
   assert sat(a,d,M)==min(M,a**d)
   for tau in range(M+1):assert sat(a,d,tau)==min(tau,sat(a,d,M));cnt+=1
# Huge binary exponent, small actual elapsed time; no full exponent evaluated.
assert sat(2,1<<8192,289)==289
assert sat(3,1<<4096,1)==1
assert sat(0,1<<2048,10)==0
print('R630:',len(new),'literal formation schemas; explicit finite arithmetic checks',cnt,'plus very large binary exponents with small cap.')
