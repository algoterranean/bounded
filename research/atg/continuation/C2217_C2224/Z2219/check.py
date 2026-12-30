from closure_h import *
from holonomy import H,raw_network,descriptor,checked_descriptor
from pathlib import Path
import random,itertools
rng=random.Random(2219)
# Verify fixed trusted arithmetic/compiler core is literal preceding source.
src=(Path(__file__).resolve().parents[2]/'C2209_C2216/G2212/check.py').read_text().split('\nrng=random.Random(2212);')[0]+'\n'
assert Path(__file__).with_name('holonomy_core.py').read_text()==src
anchor=enc((((0,1),),))
N=Evidence(anchor,c=cert(record(ANCHOR)))
F=holE(2,5,H.figure(2,True));T=holE(2,5,H.figure(2,False))
assert F.c and not F.w and T.w and not T.c
assert verify(anchor,F.F,F.c) and Q.val(T.F,T.w)
# Exact actual local raw relation over all labels in both fixed triangles.
rawchecks=0
for conflict,E in ((True,F),(False,T)):
 edges=H.figure(2,conflict);circ=H.encode(2,5,edges);assert E.F==mark(circ.raw())
 for z in itertools.product(range(4),repeat=5):
  a=mark(circ.assignment(H.rawlabels(2,z)))
  assert Q.val(E.F,a)==H.valid_edges(edges,z);rawchecks+=1
print('original G2212 exact raw HOL leaves',2,'actual raw Val labels',rawchecks)
# Independent random small affine networks: exact raw generated source,
# deterministic GF2 sign, and original formula positive witness if exists.
neg=pos=mut=0;maxrows=0
for m in range(1,4):
 for _ in range(9):
  v=rng.randrange(2,5);edges=[(i-1,i,H.rand_aff(m,rng)) for i in range(1,v)]
  edges += [(rng.randrange(v),rng.randrange(v),H.rand_aff(m,rng)) for _ in range(rng.randrange(3))]
  E=holE(m,v,edges);P,_,hol,eq=H.residual(m,v,edges);r=H.roots(m,hol)
  assert E.F==raw_network(m,v,edges)
  if r:
   assert E.w is not None and Q.val(E.F,E.w) and not E.c;pos+=1
  else:
   assert E.c is not None and verify(anchor,E.F,E.c);neg+=1
   f=frames(raw.unmark(E.c));payload=f[0][4:];d=checked_descriptor(payload,len(E.F));assert d is not None
   maxrows=max(maxrows,d[3].bit_count())
   assert not verify(anchor,E.F,E.c[:-1]);mut+=1
   assert not verify(anchor,enc(parsed(E.F)+(((0,0),),)),E.c);mut+=1
   assert checked_descriptor(payload,1) is None;mut+=1
   ff=frames(payload);fb=bytearray(ff[-1]);first=next(i for i,b in enumerate(fb) if b);fb[first]=0
   bad=b''.join(Q.frame(x) for x in ff[:-1])+Q.frame(fb)
   assert not verify(anchor,E.F,cert(record(HOL,bad)));mut+=1
print('original raw random affine networks',neg+pos,'positive',pos,'negative',neg,'bad guards',mut,'max selected rows',maxrows)
# Exact shared-variable cases: an absolute negative branch and a relative
# negative branch; ambient witness exists only in the latter branch.
R=affE(N,(1,),(1,),2,first_left=True)
A_w=mark((1,));R_w=A.lift(anchor,certificate(2,(1,),(1,)),A_w) # exact first-left witness
assert Q.val(R.F,R_w)
M=caseE(1,[F,R]);assert M.c and verify(anchor,M.F,M.c)
w=mark((1,)+raw.unmark(R_w)+(0,)*(width(M.F)-1-width(R.F)))
assert Q.val(M.F,w) and project(anchor,M.F,M.c,w)==A_w
# Root exact J and AND with unrelated witnessed positive factor; same cert grammar.
Jc=jE(M);jw=mark((0,)+raw.unmark(w));assert verify(anchor,Jc.F,Jc.c) and Q.val(Jc.F,jw) and project(anchor,Jc.F,Jc.c,jw)==A_w
Mixed=andE(Jc,T);mw=mark(raw.unmark(jw)+raw.unmark(T.w)+(0,));assert verify(anchor,Mixed.F,Mixed.c) and Q.val(Mixed.F,mw) and project(anchor,Mixed.F,Mixed.c,mw)==A_w
# Positive case requires only one witnessed branch; unknown branch waived.
U=Evidence(enc((((0,1),),)))
Pos=caseE(2,[F,R,U,T]);assert Pos.w and Q.val(Pos.F,Pos.w) and not Pos.c
# All absolute branches yield genuine negative, plus malformed arity reject.
Abs=caseE(1,[F,F]);assert Abs.c and verify(anchor,Abs.F,Abs.c)
assert not verify(anchor,Abs.F,append_cert(Abs.c,J))
assert not verify(anchor,Abs.F,cert(record(HOL,frames(raw.unmark(F.c))[0][4:]),record(CASE,b'\x01')))
for E in (M,Jc,Mixed,Abs):assert len(E.c)<=(len(E.F)+2)**6
print('mixed case actual projections',3,'positive branch lift',1,'absolute mixed case certificate',1,'shared-case root bits',len(M.F),'cert bits',len(M.c),'nested raw bits',len(Mixed.F),'nested cert bits',len(Mixed.c))
# Explicit small shared-case truth-table against original raw Val, all
# candidate bit valuations; branch width maximum with padded inactive bits.
Es=[Evidence(enc((((0,1),),)),w=mark((1,))),Evidence(enc(((),)),c=cert(record(FALSE))),Evidence(enc((((0,0),(1,1)),)),w=mark((0,0))),Evidence(enc(()),w=mark(()))]
Cp=caseE(2,Es);assert Q.val(Cp.F,Cp.w)
checks=0
for z in itertools.product((0,1),repeat=width(Cp.F)):
 sigma=z[0]+2*z[1];G=Es[sigma].F
 assert Q.val(Cp.F,mark(z))==Q.val(G,mark(z[2:2+width(G)]));checks+=1
print('explicit shared selector raw truth checks',checks)
