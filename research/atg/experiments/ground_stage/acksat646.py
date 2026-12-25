#!/usr/bin/env python3
"""R646: formed PV packed-row Ackermann cap using actual elapsed tally."""
from pathlib import Path
import json
from functools import lru_cache
from formation604 import formation,var as v,fn as f,const as c
P=Path(__file__).resolve().parent
lib=json.loads((P/'towersat638_library.json').read_text())
Z=c('0');O=f('S',Z);T=f('S',O);TH=f('S',T)
def term(n,ps,body):
    lib['symbols'].append({'name':n,'kind':'term','params':ps,'body':body(*map(v,ps))})
def rec(n,ps,g,h,b):
    lib['symbols'].append({'name':n,'kind':'rec','params':ps,'g':g,'h0':h,'h1':h,'bound':b})
M=lambda U:f('len',U);b=lambda U:f('S',M(U))
C=lambda U:f('AckPackBound646',U)
cap=lambda x,k:f('Cap606',x,k)
ix=lambda U,i:f('mul',b(U),i)
read=lambda U,r,i:f('Slice606',r,ix(U,i),b(U),C(U),C(U))
def append(U,z,i,a):
    return cap(f('add',z,f('mul',f('PowRec606',ix(U,i),C(U),C(U)),cap(a,M(U)))),C(U))
def ifroom(U,y,z,a):
    return f('If606',f('Lt606',M(y),M(U)),append(U,z,f('S',M(y)),a),z)
term('AckPackBound646',['U'],lambda U:f('smash',f('smash',U,TH),f('smash',U,TH)))
term('AckRowB646',['U','y'],lambda U,y:C(U))
term('AckBaseG646',['U'],lambda U:cap(O,M(U)))
term('AckBaseH646',['U','y','z'],lambda U,y,z:ifroom(U,y,z,f('S',f('S',M(y)))))
rec('AckBase646',['U'],'AckBaseG646','AckBaseH646','AckRowB646')
term('AckNextG646',['U','r'],lambda U,r:cap(read(U,r,cap(O,M(U))),M(U)))
term('AckNextH646',['U','r','y','z'],lambda U,r,y,z:ifroom(U,y,z,read(U,r,cap(read(U,z,M(y)),M(U)))))
term('AckNextB646',['U','r','y'],lambda U,r,y:C(U))
rec('AckNext646',['U','r'],'AckNextG646','AckNextH646','AckNextB646')
term('AckOuterG646',['U'],lambda U:f('AckBase646',U,U))
term('AckOuterH646',['U','y','z'],lambda U,y,z:f('AckNext646',U,z,U))
rec('AckOuter646',['U'],'AckOuterG646','AckOuterH646','AckRowB646')
term('AckDiag646',['H','U'],lambda H,U:read(U,f('AckOuter646',U,H),cap(M(H),M(U))))
term('AckClock646',['a','H','U'],lambda a,H,U:f('Eq606',f('PowSat630',a,M(U),f('AckDiag646',H,U)),M(U)))
basis=formation(lib)
(P/'acksat646_library.json').write_text(json.dumps(lib,indent=2)+'\n')
new={k:s for k,s in basis['schemas'].items() if '646' in k}
(P/'acksat646_schemas.json').write_text(json.dumps(new,indent=2)+'\n')

def row(M,k):
    r=[min(M,i+1) for i in range(M+1)]
    for _ in range(k):
        q=[r[min(1,M)]]
        for i in range(M): q.append(r[q[-1]])
        r=q
    return r

def packed(M,k):
    b=M+1; C=1<<(2*M+1)**2
    read=lambda r,i:(r>>(i*b))&((1<<b)-1)
    p=min(1,M)
    for i in range(1,M+1): p=min(C,p+(min(M,i+1)<<(i*b)))
    for _ in range(k):
        q=min(M,read(p,min(1,M)))
        for i in range(1,M+1):
            a=min(M,read(p,min(M,read(q,i-1))))
            q=min(C,q+(a<<(i*b)))
        p=q
    return [read(p,i) for i in range(M+1)]

# Standard small closed forms: A0=x+1, A1=x+2, A2=2x+3, A3=2^(x+3)-3.
# For k>=4 test independently against recursively computed capped individual values.
@lru_cache(None)
def ref(M,k,x):
    if x>=M: return M
    if k==0: return min(M,x+1)
    if k==1: return min(M,x+2)
    if k==2: return min(M,2*x+3)
    if k==3: return min(M,(1<<(x+3))-3)
    q=ref(M,k-1,1)
    for _ in range(x): q=ref(M,k-1,q)
    return q

def pow_sat(a,x,M):
    p=min(1,M)
    for bit in bin(x)[2:] if x else '':
        p=min(M,p*p)
        if bit=='1': p=min(M,p*a)
    return p

N=0; K=0
for M in range(65):
 for k in range(10):
  r=row(M,k); p=packed(M,k)
  assert r==p
  for x,vv in enumerate(r):
   assert vv==ref(M,k,x)
   N+=1
  q=r[min(k,M)]
  if k>=M: assert q==M
  dref=ref(M,k,k)
  for a in range(2,12):
   assert pow_sat(a,q,M)==min(M,a**dref)
   K+=1
# Huge Ackermann degree, small cap; no uncapped Ackermann call.
assert row(289,1000)[289]==289
assert row(0,10000)==[0]
assert row(1,10000)==[1,1]
print(f'R646: {len(new)} literal schemas; {N} packed cell checks; {K} clock checks; heights >=1000, cap 289.')
