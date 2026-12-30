from hilbert3212 import *
from random import Random
rng=Random(3212)
# Generic identity on arbitrary layered circuits, no assumption that they refute.
# Fixed native polynomial system uses n=2,k=2 and all original equation lanes.
generic=0
for p in (2,3,5):
 n=k=2;nv=3*n*k;N=n**3;T=[rng.randrange(p)for _ in range(N)]
 G=Wide(2*nv+N,p);a=G.X
 # Deliberately repeated input and shared child (including common original X).
 u=G.prod([a[0],a[nv],a[nv],a[nv+1]])
 v=G.sum([u,a[-1],a[0],G.const[-1]])
 out=G.prod([u,v,v,G.sum([a[nv],a[nv+1]])])
 C,coeff,A,B=linearize(G.G,out,T,n,k,p)
 D,root=assemble(C,coeff,nv)
 F=Field(p,(0,1));dg=D.lower(root).G;gg=G.lower(out).G
 for _ in range(20):
  x=[rng.randrange(p)for _ in range(nv)];e=equations(T,n,k,x,F)
  want=F.add(evalg(gg,x+e,F),F.neg(evalg(gg,x+[0]*len(e),F)))
  assert evalg(dg,x+e,F)==want
  assert evalg(dg,x+[0]*len(e),F)==0
  r=[rng.randrange(p)for _ in e];s=[rng.randrange(p)for _ in e]
  assert evalg(dg,x+[F.add(i,j)for i,j in zip(r,s)],F)==F.add(evalg(dg,x+r,F),evalg(dg,x+s,F))
  generic+=1
print("generic signed shared/repeated-child finite-difference transport",generic,flush=True)
p=Path(__file__).resolve().parents[2]/'C3193_C3200'/'G3196'/'controls.py'
exec(compile(p.read_text().split('max1=check(')[0],str(p),'exec'))
for p,q in [(3,2),(5,3)]:
 T,n,k,w,A,B,Fext=family(p,q,0,True);meta={}
 pkt,raw,C,coeff=compile_hilbert(T,n,k,p,A,B,meta)
 nv=3*n*k;N=n**3;G,f,d=parse(raw,2*nv+N,p,n);F=Field(p,f)
 assert lower_hilbert(pkt,nv,nv+N,p,n,meta['wide_depth'])==raw
 assert lower_hilbert(pkt,nv,nv+N,p,n,meta['wide_depth']-1)is None
 assert lower_hilbert(pkt[:-1]+b'\0',nv,nv+N,p,n,1000)is None
 assert lower_hilbert(pkt,nv,nv+N-1,p,n,1000)is None
 assert evalg(G,w+equations(T,n,k,w,Fext),Fext)==1
 for _ in range(3):
  x=[rng.randrange(F.q)for _ in range(nv)]
  assert evalg(G,x+[0]*(nv+N),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1
 pt=encode_digits(sum((digits(v,F.m,p)for v in x),()),p)+b'\1'
 assert hilbert_evalids_paid(encode_digits(T,p)+b'\1',n,b'\1'*(p+1),b'\1'*(k+1),pkt,pt,1000)
 print("actual linear-placeholder tight IPS",p,n,k,meta,"binary bits",len(raw),flush=True)

# Exact formal polynomial check (no finite-field point sampling), using a
# tiny original one-slot equation system and repeated/shared consumers.
def symbolic(G,inputs,p):
    v=[];D=len(next(iter(inputs[0])))
    zero=(0,)*D
    def add(a,b):
        r=dict(a)
        for m,c in b.items():
            r[m]=(r.get(m,0)+c)%p
            if not r[m]:del r[m]
        return r
    def mul(a,b):
        r={}
        for m,c in a.items():
            for t,d in b.items():
                j=tuple(x+y for x,y in zip(m,t));r[j]=(r.get(j,0)+c*d)%p
                if not r[j]:del r[j]
        return r
    for op,a in G:
        if op==0:r={zero:a[0]}if a[0]else {}
        elif op==1:r=inputs[a[0]]
        else:
            r={}if op==2 else {zero:1};f=add if op==2 else mul
            for i in a:r=f(r,v[i])
        v.append(r)
    return v,add,mul

for p in (2,3,5):
 n=k=1;nv=3;m=4;T=[1];G=Wide(nv+m,p)
 X=G.X
 u=G.prod([X[0],X[3],X[3],X[4]])
 v=G.sum([u,X[2],X[6],X[6]])
 out=G.prod([u,v,v])
 C,coeff,a,b=linearize(G.G,out,T,n,k,p)
 C,coeff=prune_coeff(C,coeff,nv);D,r=assemble(C,coeff,nv)
 XX=[{tuple(int(i==j)for i in range(nv)):1}for j in range(nv)]
 E=Wide(nv,p);eq=equations_wide(E,T,n,k);ev,add,mul=symbolic(E.G,XX,p);F=[ev[j]for j in eq]
 orig,_,_=symbolic(G.G,XX+F,p)
 oldzero,_,_=symbolic(G.G,XX+[{}]*m,p)
 expected=add(orig[out],{m:(-v)%p for m,v in oldzero[out].items()})
 actual,_,_=symbolic(D.G,XX+F,p)
 assert actual[r]==expected
 VV=[{tuple(int(i==j)for i in range(nv+m)):1}for j in range(nv+m)]
 actual,_,_=symbolic(D.G,VV,p)
 assert all(sum(m[nv:])==1 for m in actual[r])
 print("formal polynomial signed identity and total placeholder degree1",p,len(expected),len(actual[r]),flush=True)
