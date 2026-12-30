from depth3204 import *
from random import Random
rng=Random(3204)
checks=0
for p in (2,3,5,7):
 for n in range(1,6):
  for _ in range(8):
   A=[[rng.randrange(p)for _ in range(n)]for _ in range(n)]
   C=Wide(n*n,p);M=[C.X[i*n:(i+1)*n]for i in range(n)]
   ad,dt=C.adj_det(M)
   for i in range(n):
    for j in range(n):
     G=C.lower(ad[i][j]).G
     F=Field(p,(0,1)) # Fp itself (formal modulus x)
     result=evalg(G,sum(A,[]),F)
     a=det0([[A[r][s]for s in range(n)if s!=i]for r in range(n)if r!=j],p)
     assert result==((-1)**(i+j)*a)%p
     checks+=1
   assert evalg(C.lower(dt).G,sum(A,[]),F)==det0(A,p);checks+=1
print("exact clow determinants + cofactors",checks,flush=True)
# Actual G3196 p3 outside-old-threshold fixture, no change to field equations.
p=Path(__file__).resolve().parents[2]/'C3193_C3200'/'G3196'/'controls.py'
exec(compile(p.read_text().split('max1=check(')[0],str(p),'exec'))
T,n,k,w,A,B,Fext=family(3,2,0,True);meta={}
pkt,C,out=compile_depth(T,n,k,3,A,B,meta)
nv=3*n*k;N=n**3;G,f,d=parse(pkt,2*nv+N,3,n);F=Field(3,f)
assert evalg(G,w+equations(T,n,k,w,Fext),Fext)==1
for _ in range(4):
 x=[rng.randrange(F.q)for _ in range(nv)]
 assert evalg(G,x+[0]*(nv+N),F)==0
 assert evalg(G,x+equations(T,n,k,x,F),F)==1
print("actual depth-reduced tight IPS",meta,"packet bits",len(pkt),flush=True)
wide=pack_wide(C,out,f)
assert lower_wide(wide,2*nv+N,3,n,meta["wide_depth"])==pkt
assert lower_wide(wide,2*nv+N,3,n,meta["wide_depth"]-1) is None
assert lower_wide(wide[:-1]+b'\0',2*nv+N,3,n,meta["wide_depth"]) is None
pt=encode_digits(sum((digits(v,F.m,3)for v in x),()),3)+b'\1'
assert wide_evalids_paid(encode_digits(T,3)+b'\1',n,b'\1'*4,b'\1'*(k+1),wide,pt,meta["wide_depth"])
print("actual wide packet bits",len(wide),"exact lowering and original paid evaluation; two rejects",flush=True)

T,n,k,w,A,B,Fext=family(5,3,0,True);meta={}
pkt,C,out=compile_depth(T,n,k,5,A,B,meta);nv=3*n*k;N=n**3
G,f,d=parse(pkt,2*nv+N,5,n);F=Field(5,f)
assert evalg(G,w+equations(T,n,k,w,Fext),Fext)==1
x=[rng.randrange(F.q)for _ in range(nv)]
assert evalg(G,x+[0]*(nv+N),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1
wide=pack_wide(C,out,f)
assert lower_wide(wide,2*nv+N,5,n,100)==pkt
pt=encode_digits(sum((digits(v,F.m,5)for v in x),()),5)+b'\1'
assert wide_evalids_paid(encode_digits(T,5)+b'\1',n,b'\1'*6,b'\1'*(k+1),wide,pt,100)
print("actual uniform-depth p5 tight IPS",meta,"wide bits",len(wide),"binary bits",len(pkt),flush=True)
