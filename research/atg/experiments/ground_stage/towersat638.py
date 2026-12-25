#!/usr/bin/env python3
"""R638 exact bounded notation-recursive tower cap and finite arithmetic checks."""
from pathlib import Path
import json
from formation604 import formation,var as v,fn as f,const as c
HERE=Path(__file__).resolve().parent
lib=json.loads((HERE/'powsat630_library.json').read_text())
M=v('M');a=v('a');tau=v('tau');H=v('H');y=v('y');z=v('z')
ONE=f('S',c('0'));TWO=f('S',ONE)
lib['symbols'] += [
 {'name':'TowerSat638G','kind':'term','params':['M'],'body':f('Cap606',ONE,M)},
 {'name':'TowerSat638H','kind':'term','params':['M','y','z'],'body':f('PowSat630',TWO,M,z)},
 {'name':'TowerSat638','kind':'rec','params':['M'],'g':'TowerSat638G','h0':'TowerSat638H','h1':'TowerSat638H','bound':'SubRec606G'},
 {'name':'TowerClock638','kind':'term','params':['a','tau','H'],'body':f('Eq606',f('PowSat630',a,tau,f('TowerSat638',tau,H)),tau)}
]
basis=formation(lib)
(HERE/'towersat638_library.json').write_text(json.dumps(lib,indent=2)+'\n')
new={k:v for k,v in basis['schemas'].items() if '638' in k}
(HERE/'towersat638_schemas.json').write_text(json.dumps(new,indent=2)+'\n')
def sat(a,d,M):
    p=min(M,1)
    for b in bin(d)[2:] if d else '':
        p=min(M,p*p)
        if b=='1': p=min(M,a*p)
        assert 0<=p<=M
    return p
def tower(M,H):
    q=min(M,1)
    for _ in range(H.bit_length()):
        q=sat(2,q,M)
    return q
ds=[1,2,4,16,65536]
cnt=0
for M in range(129):
 for h,d in enumerate(ds):
  H=(1<<h)-1
  q=tower(M,H)
  assert q==min(M,d)
  # Contents of H are irrelevant: only |H| matters.
  if h: assert q==tower(M,1<<(h-1))
  for a in range(2,13):
   relation = (M<=a**d) if d<=16 else (M<=2**16)
   assert (sat(a,q,M)==M)==relation
   cnt+=1
# Direct finite semantic equality for the absorption gate at every tested cap.
for M in range(1,1000):
 assert sat(2,M,M)==M
# Height ten thousand must never materialize the tower value.
assert tower(289,(1<<10000)-1)==289
assert tower(0,1<<10000)==0
assert tower(1,1<<10000)==1
assert tower(2**4096+1,1<<50)==2**4096+1
print('R638:',len(new),'literal formation schemas;',cnt,'finite clock checks; 999 absorption checks; capped height >= 10000.')
