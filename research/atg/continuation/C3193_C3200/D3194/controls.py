from pathlib import Path
from itertools import product
from collections import Counter
from random import Random
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3185_C3192/D3186'))
sys.path.insert(0,str(base/'C3169_C3176/D3170'))
import invertible3186 as ST
import pad_transport as P
import pencil as X
rng=Random(3194)
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]],[[(0,True),(0,False),(0,True)]]]
checks=0;actual_checked=0;maxr=0;easychecks=0;maxbits=0
for z,F in enumerate(fixtures):
 raw=ST.N.encode_formula(F);F0,D=ST.build(raw);R=ST.ST.compile_system(D.eqs)
 n,_,s=R.dim;m=n//3;k=R.k;c=k-n
 L=sum(map(len,F0));Pcount=sum(l>0 for clause in F0 for l in clause);C=len(F0)
 v2=sum(t>=2 for t in Counter(abs(l) for clause in F0 for l in clause).values())
 e=5+Pcount+L+3*C;a=11+3*Pcount+3*L+7*C;b=4+int(C>0)+Pcount+L+2*C+v2
 assert len(D.eqs)==e and m==e+a and len(R.matrices)==4*a+b
 assert len(R.matrices)-3*m==Pcount+L+v2+int(C>0)
 assert s>n and c>=2*m
 S=X.actual_slices(R);piv=[i for i in range(n)if i%3!=2]
 pivotMask=sum(1<<j for j in piv)
 for h,T in enumerate(S):
  for i in piv:assert T[i]&pivotMask == ((1<<i)if h==s-1 else 0)
 # Generate actual 4 all-false source anti assignments with varying x,t.
 As=[]
 for j in range(4):
  anti={i:rng.randrange(2)for i in range(D.n)};anti[D.t]=j&1
  for op,w,u,v in D.gates:
   anti[w]=1^(u if op=='const' else anti[u]^anti[v] if op=='add' else anti[u]&anti[v])
  assert all(not ST.ST.eval_eq(q,anti,ST.mul2)for q in D.eqs)
  s0={v:1^anti[x]for x,v in R.central.items()}
  s0.update({v:anti[x]for v,x in R.copies.items()})
  for v,src in R.auxiliaries:s0[v]=s0[src]
  mask=[s0[i] for i in range(s-1)]+[1]
  AA=X.combo(S,mask);Ai=X.inverse(AA);assert Ai is not None
  As.append((AA,Ai,mask))
 # Random masks arbitrary including invalid A. Every invertible one has
 # constant coefficient 1 by pivot argument.
 for j in range(16):
  mask=[rng.randrange(2)for _ in range(s)]
  A=X.combo(S,mask);Ai=X.inverse(A)
  if Ai is not None:
   assert mask[-1]==1;As.append((A,Ai,mask))
  if mask[-1]==0:assert Ai is None
 obs=0;local=0
 for A,Ai,am in As:
  for _ in range(12):
   bm=[rng.randrange(2)for _ in range(s)];B=X.combo(S,bm)
   E=X.xor(B,A)if bm[-1]else B
   assert all(E[i]&pivotMask==0 for i in piv)
   rE=X.rank(E);r=X.forbenius(Ai,B)
   assert r<=rE<=2*m<=c
   obs+=1;local=max(local,r)
   # Actual square padding scalar blocks, arbitrary binary B there.
   p=s-n+1;zpad=2
   Ap=X.block_scalar(A,[1]*(p+zpad));Aip=X.block_scalar(Ai,[1]*(p+zpad))
   Bp=X.block_scalar(B,[rng.randrange(2)for _ in range(p+zpad)])
   assert X.forbenius(Aip,Bp)==r
 checks+=obs;maxr=max(maxr,local)
 # Independent actual dense check of chosen A,B+square scalar masks and CP.
 s4,ok=ST.evaluate(D,[0]*D.n,2,ST.mul4);assert ok
 w4=R.witness(s4,ST.mul4);assert ST.valid4(R,ST.pack4(w4))
 old=P.unpack(w4,R.dim);shape,core,axis=P.eq_core(n,s)
 Q=P.pad(R.T,R.dim,old,shape,core,axis)
 side=Q.d[0];p=max(2,2*c-side)if z<2 else 2
 dd,cc,ax=P.diag_core(p);Q2=P.pad(Q.T,Q.d,Q.terms,dd,cc,ax)
 # actual dense state selected slice check, independent of sparse masks
 A,Ai,am=As[0];bm=[rng.randrange(2)for _ in range(s)];B=X.combo(S,bm)
 ha=[j for j,b in enumerate(am)if b]+[s]+list(range(side,side+p))
 # equalization core one slice, all p core coordinates share same scalar.
 padb=[rng.randrange(2)for _ in range(1+p)]
 hb=[j for j,b in enumerate(bm)if b]+([s]if padb[0]else [])+[side+i for i,b in enumerate(padb[1:])if b]
 side2=Q2.d[0]
 da=X.row_mask(ST.mat(Q2.T,Q2.d,ha),side2);db=X.row_mask(ST.mat(Q2.T,Q2.d,hb),side2)
 assert da==X.block_scalar(A,[1]*(shape[0]+p))
 assert db==X.block_scalar(B,[padb[0]]*shape[0]+padb[1:])
 assert X.forbenius(X.inverse(da),db)==X.forbenius(Ai,B)
 assert P.check(Q2.T,Q2.d,Q2.terms,ST.mul4);actual_checked+=1;maxbits=max(maxbits,len(Q2.T))
 if z<2:
  # Exact same n, k, concise shape, rank_GF4 and all detector bounds:
  # easy binary dual-number multiplication blocks and scalar factors.
  assert side2>=2*c
  d=(side2,)*3;Y=bytearray(side2**3);terms=[]
  def unit(i):return P.unit(side2,i)
  for h in range(c):
   i=2*h;j=i+1;a0=unit(i);a1=unit(j);ab=tuple(x^y for x,y in zip(a0,a1))
   terms.extend([(a0,a0,ab),(a1,a1,a1),(ab,ab,a1)])
   for u,v,w in [(i,i,i),(i,j,j),(j,i,j)]:Y[(u*side2+v)*side2+w]=1
  for i in range(2*c,side2):
   terms.append((unit(i),)*3);Y[(i*side2+i)*side2+i]=1
  assert len(terms)==len(Q2.terms)==side2+c
  assert P.check(Y,d,terms,ST.mul2) and P.check(Y,d,terms,ST.mul4)
  assert P.flat_ranks(Y,d)==d
  # any coefficient on second/epsilon slice =1 makes A invertible.
  eam=[0]*side2;ebm=[rng.randrange(2)for _ in range(side2)]
  for h in range(c):eam[2*h]=rng.randrange(2);eam[2*h+1]=1
  for i in range(2*c,side2):eam[i]=1
  EA=X.row_mask(ST.mat(Y,d,[i for i,b in enumerate(eam)if b]),side2)
  EB=X.row_mask(ST.mat(Y,d,[i for i,b in enumerate(ebm)if b]),side2)
  assert X.forbenius(X.inverse(EA),EB)<=c;easychecks+=1
 print('actual ST pencil raw',len(raw),'m',m,'N',n,'defect',c,'invertible mask count',len(As),'pair detector tests',obs,'max detector rank',local,'bound',2*m,'actual padded side',side2,'dense bits',len(Q2.T),flush=True)
# Exhaust every 3x3 pivot-border pencil over F2 (one abstract m=1).
V=[]
for t,x,y,z0,z1,z2 in product((0,1),repeat=6):
    V.append((t|(x<<2),2*t|(y<<2),z0|(z1<<1)|(z2<<2)))
small=0
for A in V:
 Ai=X.inverse(A)
 if Ai is not None:
  assert A[0]&1
  for B in V:
   assert X.forbenius(Ai,B)<=2;small+=1
print('actual ST detector pairs',checks,'actual dense padded mask/CP checks',actual_checked,'easy same fingerprint',easychecks,'max padded bits',maxbits,'abstract all m1 pencil pairs',small,flush=True)
