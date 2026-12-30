from pathlib import Path
import contextlib,io
from itertools import product
import pad_transport as P
base=Path(__file__).resolve().parents[2];prior=base/'C3137_C3144/ROOT3143/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
 env={'__file__':str(prior)};exec(compile(prior.read_text().split('checks=positives=')[0],str(prior),'exec'),env)
ST=env['ST'];N=env['N'];build=env['build'];eval_source=env['eval_source'];mul2=env['mul2'];mul4=env['mul4'];inv4=lambda a:mul4(a,a)
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]]]
checks=0;pos=0;neg=0;mix=0;maxT=0
for iz,F in enumerate(fixtures):
 raw=N.encode_formula(F);_,D=build(raw);red=ST.compile_system(D.eqs);d=red.dim;k=red.k
 s4,ok=eval_source(raw,D,[0]*D.n,2,mul4);assert ok
 w4=P.unpack(red.witness(s4,mul4),d);assert P.check(red.T,d,w4,mul4)
 shape,C,axis=P.eq_core(*d[::2]);assert axis is not None
 A=P.pad(red.T,d,w4,shape,C,axis);assert len(set(A.d))==1
 rank=P.flat_ranks(A.T,A.d);assert rank==A.d
 δ=max(k-x for x in d);k0=k+A.q
 assert k0-A.d[0]==δ
 # Actual polynomial-sized relative epsilon=1/4 witness for first two cases.
 p=k0 if iz<2 else 2
 dd,cc,ax=P.diag_core(p);B=P.pad(A.T,A.d,A.terms,dd,cc,ax);K=len(B.terms)
 assert K==k0+p and P.flat_ranks(B.T,B.d)==B.d and K-B.d[0]==δ
 if iz<2:assert δ**4<=K**3
 assert P.check(B.T,B.d,B.terms,mul4)
 a0,_=P.reverse(B,B.terms,mul4,inv4);assert P.check(A.T,A.d,a0,mul4)
 w0,_=P.reverse(A,a0,mul4,inv4);assert len(w0)==k and P.check(red.T,d,w0,mul4)
 # Deliberate mixed cancellation pair inserted first forces pivot correction.
 mm=tuple(tuple(int(i in (0,d[j])) for i in range(A.d[j]))for j in range(3))
 aa=[mm,mm]+A.terms
 assert P.check(A.T,A.d,aa,mul4)
 w1,mx=P.reverse(A,aa,mul4,inv4);assert len(w1)==k+2 and P.check(red.T,d,w1,mul4);mix+=mx
 good=next((x for x in product((0,1),repeat=D.n)if N.raw_verify(raw,x)),None)
 if good is not None:
  s2,ok=eval_source(raw,D,good,0,mul2);assert ok
  W=P.unpack(red.witness(s2,mul2),d);A2=P.pad(red.T,d,W,shape,C,axis);B2=P.pad(A2.T,A2.d,A2.terms,dd,cc,ax)
  assert P.check(B2.T,B2.d,B2.terms,mul2)
  V,_=P.reverse(B2,B2.terms,mul2,lambda _:1);V,_=P.reverse(A2,V,mul2,lambda _:1)
  assert P.check(red.T,d,V,mul2);pos+=1
 else:neg+=1
 checks+=1;maxT=max(maxT,len(B.T))
 print('actual SAT split raw',len(raw),'old',d,k,'square',A.d[0],k0,'padded',B.d[0],K,'abs defect',δ,'dense bits',len(B.T),'relative quarter',δ**4<=K**3,'F2 SAT',good is not None,flush=True)
# Opposite rectangle direction n>c, actual matrix tensor full row/col rank.
d=(3,3,1);terms=[(P.unit(3,i),P.unit(3,i),(1,))for i in range(3)]
T=bytes(int(i==j)for i,j in product(range(3),repeat=2));s,C,axis=P.eq_core(3,1)
A=P.pad(T,d,terms,s,C,axis);assert A.d==(6,6,6) and P.flat_ranks(A.T,A.d)==A.d and P.check(A.T,A.d,A.terms,mul2)
w0,_=P.reverse(A,A.terms,mul2,lambda _:1);assert P.check(T,d,w0,mul2)
assert mix>0
# Integer-only asymptotic metric arithmetic (no giant paid tensor allocated).
ct=0
for side in (1,2,10,100,1000):
 for k in (side,2*side,3*side):
  for B in (2,3,4,8):
   p=k**B;z=k+p;δ=k-side
   assert δ**B<=z
   assert (δ**(3*B))*((side+p)**3)**(B-1)<=z**(3*B) # conservative paid bit size relation
   ct+=1
print('square equalization GF4 transports',checks,'F2 positive',pos,'standard F2 negative',neg,'mixed pivot corrections',mix,'opposite shape actual',A.d,'max dense bits',maxT,'relative metric arithmetic only',ct,flush=True)
