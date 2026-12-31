from rect3220 import *
from random import Random
rng=Random(3220)
p=Path(__file__).resolve().parents[2]/'C3193_C3200'/'G3196'/'controls.py'
exec(compile(p.read_text().split('max1=check(')[0],str(p),'exec'))
# All block identities exact on arbitrary candidate values; original residual
# errors do not imply left inverse. Actual detector negative tensors fixed.
checks=0
for p,q in [(3,2),(5,3)]:
 T,n,k,w,A,B,Fext=family(p,q,0,True)
 G,O,M=actual_source(T,n,k,p,A,B);r=M['r'];assert r==p*(k-n)+1
 assert len(O['W'])==p*k and len(O['W'][0])==p*k+1
 Fp=Field(p,(0,1));x=[rng.randrange(p)for _ in range(3*n*k)]
 v=eval_all(G,x,Fp);V={key:values(O[key],v)for key in ('W','L','product','F','S','Q','Hsum','C','U','V','D','E','LL','M')}
 RR=[values(a,v)for a in O['R']];TT=[values(a,v)for a in O['T']]
 assert [v[j]for j in O['eq']]==equations(T,n,k,x,Fp)
 assert V['product']==mm(V['L'],V['W'],p)
 S,Q,F=V['S'],V['Q'],V['F'];r=M['r'];L0=M['L0'];CJ=M['CJ']
 TL=zeros(r,r)
 for j in range(p):
  TL=add(TL,mm(mm(mm(mm(mm(L0,TT[j],p),Q,p),Q,p),RR[j],p),CJ,p),p)
 assert [row[:r]for row in V['product'][:r]]==TL
 for j in range(p):
  assert [row[r+j*n:r+(j+1)*n]for row in V['product'][:r]]==mm(mm(mm(L0,TT[j],p),Q,p),F,p)
  assert [row[:r]for row in V['product'][r+j*n:r+(j+1)*n]]==mm(mm(mm(S,Q,p),RR[j],p),CJ,p)
  for l in range(p):
   assert [row[r+l*n:r+(l+1)*n]for row in V['product'][r+j*n:r+(j+1)*n]]==(mm(S,F,p)if l==j else zeros(n,n))
  checks+=1
 # exact displacement error, no false implication from arbitrary x
 D,E,U,VV,L,M0,C=V['D'],V['E'],V['U'],V['V'],V['LL'],V['M'],V['C']
 EV=mm(E,VV,p);Bt=mm(U,EV,p)
 left=sub(sub(mm(F,C,p),mm(L,F,p),p),mm(mm(M0,Q,p),EV,p),p)
 right=add(mm(mm(F,M['Ai'],p),sub(M['B'],Bt,p),p),mm(mm(mm(sub(D,power(D,p,p),p),VV,p),S,p),EV,p),p)
 assert left==right
 # Source CNF gate constraints exact (arbitrary invalid CP fails only residual units)
 nv=3*n*k;marked=[int(v[i]==j)for i in range(len(G.G))for j in range(p)]
 rows=list(gate_rows(G,O['eq']))
 bad=[row for row in rows if not any(bool(marked[abs(l)-1])==(l>0)for l in row)]
 assert len(bad)==sum(v[j]!=0 for j in O['eq'])
 print("actual detector rectangular source",p,n,k,"rows×cols",p*k,p*k+1,"gates",len(G.G),"CNF clauses",len(rows),"bad original residuals",len(bad),flush=True)
# Genuine valid factor assignment with invertible A and selectable r<=pc,
# construct W with left inverse without claiming impossible tall-to-wide contradiction.
p=n=3;k=4;A=[1]*3;B=[0,1,2]
for tries in range(10000):
 x=[rng.randrange(p)for _ in range(3*n*k)]
 T=[sum(x[3*n*l+i]*x[3*n*l+n+j]*x[3*n*l+2*n+h]for l in range(k))%p for i,j,h in product(range(n),repeat=3)]
 z=actual_source(T,n,k,p,A,B,1)
 if z is None:continue
 G,O,M=z;v=eval_all(G,x,Field(p,(0,1)));W,L=values(O['W'],v),values(O['L'],v)
 assert not any(v[j]for j in O['eq'])and mm(L,W,p)==eye(1+p*n)
 m,a=len(W),len(W[0]);steps=0
 while a:
  s=shrink(W,L,p);assert s is not None
  W2,L2,W,L,c,u=s
  assert mm(L2,W2,p)==eye(a)
  if a>1:assert mm(L,W,p)==eye(a-1)
  m-=1;a-=1;steps+=1
 print("valid original CP left inverse and exact elimination",p,n,k,"steps",steps,"start dimensions",p*k,1+p*n,flush=True)
 break
else:raise AssertionError('positive control missing')
# Arbitrary off-invariant inputs: bottom-right product after column
# elimination equals corresponding submatrix of E^-1(LW)E.
for p in (2,3,5):
 for m in range(1,6):
  for a in range(2,7):
   for _ in range(8):
    W=[[rng.randrange(p)for _ in range(a)]for _ in range(m)]
    L=[[rng.randrange(p)for _ in range(m)]for _ in range(a)]
    s=shrink(W,L,p)
    if s is None:continue
    V,K,Vr,Kr,c,u=s
    E=eye(a);Ei=eye(a)
    for j in range(1,a):E[0][j]=(-c[j])%p;Ei[0][j]=c[j]
    expect=mm(mm(Ei,mm(L,W,p),p),E,p)
    assert mm(K,V,p)==expect
    if m>1:assert mm(Kr,Vr,p)==[row[1:]for row in expect[1:]]
    checks+=1
print("exact field source block and elimination transport checks",checks,flush=True)
