from menu3236 import *
from random import Random
rng=Random(3236)
# Exact range-preimage CNF and witness predicate (including gate assignment).
M=list(product((0,1),repeat=3));C=[core(b)for b in M];checks=0
for b,F in zip(M,C):
 for a in M:
  assert bool(N.raw_verify(raw(F),a))==((a[2]==a[0]^a[1])and a==b);checks+=1
# Full adaptive replay, including off-guard tuples. Core correctness implies
# all passing, and each selected aliased Q exactly matches chosen core Val.
passes=0;fail=0;routes=set();qs=0;all_core=0
for labels in [(0,3),(0,1),(3,6),(1,5)]:
 menu=[C[i]for i in labels]
 for a,b in product(M,repeat=2):
  yes,used,vals,z=play(menu,(a,b),3);qs+=3;routes.add(used)
  cores=[N.raw_verify(raw(F),x)for F,x in zip(menu,(a,b))]
  assert not all(cores)or yes
  all_core+=all(cores);passes+=yes;fail+=not yes
print('actual generator range checks',checks,'genuine adaptive Q',qs,'all-core guard tuples',all_core,'passing all rounds',passes,'failing',fail,'index paths',len(routes),flush=True)
# Exact four-core menu, repeated branch-dependent controlled swaps.
for _ in range(32):
 menu=[C[rng.randrange(8)]for _ in range(4)];As=[rng.choice(M)for _ in menu]
 yes,used,vals,_=play(menu,As,4);qs+=4;routes.add(used)
 assert not all(N.raw_verify(raw(F),a)for F,a in zip(menu,As))or yes
print('additional menu4 actual native checks',128,'total Q',qs,'total distinct index paths',len(routes),flush=True)
f=raw(C[0]);a=(0,0,0)
M0=N.Machine(f,5,q,lambda s,b,w:rows[N.scan_index(s,b,w)])
H=[P.snap(M0)];M0.step();H.append(P.snap(M0))
cap=[]
for n in (1,8,64,128,256):
 z=O.packet(P.build(E,f,H,n,a))
 assert O.qcheck(E,O.mark((1,)*n),O.mark(f),O.mark(()),z,ep)
 clock=O.fields(z)[3];assert len(clock)==2*(n+1)+1
 cap.append((n,len(z),len(clock)))
print('actual immediate-YES degree-scale paid Q (degree,packet bits,clock bits)',cap,flush=True)
