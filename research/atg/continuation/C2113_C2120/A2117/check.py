import importlib.util,sys,random,itertools
from pathlib import Path
base=Path(__file__).resolve().parents[2]
A={};exec((base/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
s=importlib.util.spec_from_file_location('a2109',base/'C2105_C2112/A2109/syndrome.py');B=importlib.util.module_from_spec(s);sys.modules[s.name]=B;s.loader.exec_module(B)
def eq(V,a):return [(v,(a>>k)&1) for k,v in enumerate(V)]
def tests(n,C):
 X=A['Cert'](n,C);R=X.R;P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);N=1<<d;counts=[0,0,0]
 def tab(V,P):return R.plus(*(X.delta(eq(V,a)) for a in P))
 def U(V,P):return tab(V,set(range(1<<len(V)))-P)
 def special(L,V,c,f,kmax):
  out={}
  for k,v in enumerate(V[:kmax]):
   cof=[]
   for bit in (0,1):
    mask=(1<<k)-1
    vals={x>>(k+1) for x in f if x&mask==c&mask and (x>>k)&1==bit}
    cof.append(tab(V[k+1:],vals))
   out=X.vp(out,X.vm(R.plus(*cof),X.deriv(L,(v,(c>>k)&1))))
  tail=tab(V[kmax:],{x>>kmax for x in f if x&((1<<kmax)-1)==c&((1<<kmax)-1)})
  assert X.calc(out)==R.mul(X.delta(L),R.plus(tab(V,f),tail))
  return out
 def rec(i,p,E):
  ch=[(tuple(W),rec(j,i,tuple(W))) for j,W in adj[i] if j!=p];finish=[]
  for alpha in range(1<<len(H[i])):
   V=tuple(loc[i]);L=eq(H[i],alpha);D=X.delta(L)
   def label(W):return sum((((B.coeff(H[i],v)&alpha).bit_count()&1)<<k) for k,v in enumerate(W))
   reach={s for s in range(N) if any(B.solve(L+eq(V,s)+[(v,b)]) is not None for v,b in C[i])}
   cert={}
   for s in set(range(N))-reach:cert=X.vp(cert,X.local_pair(L+eq(V,s),i))
   oldU=U(V,reach);assert X.calc(cert)==R.mul(D,oldU)
   for W,(Z,Q,childU,childCert) in ch:
    b=label(W);S=Q[b];Znew=tuple(x^y for x,y in zip(V,Z));newreach=B.conv(reach,S,N)
    newU=U(Znew,newreach);childCond=U(Z,S);mismatch={}
    for a,t in itertools.product(reach,S):
     mismatch=X.vp(mismatch,special(L+eq(V,a)+eq(Z,t),Znew,a^t,set(range(N))-newreach,d))
    assert X.calc(mismatch)==R.times(D,newU,R.plus(R.one,oldU),R.plus(R.one,childCond))
    bad={(s<<len(W))|e for e in Q for s in range(N) if s not in Q[e]}
    cert=X.vp(X.vm(newU,cert),X.vm(R.times(D,newU,R.plus(R.one,oldU)),childCert),X.vm(R.mul(newU,R.plus(R.one,oldU)),special(L,W+Z,b,bad,len(W))),mismatch)
    assert X.calc(cert)==R.mul(D,newU)
    V,reach,oldU=Znew,newreach,newU;counts[0]+=1;counts[2]+=1
   finish.append((L,D,label(E),reach,cert,V))
  Z=finish[0][-1];assert all(x[-1]==Z for x in finish)
  Q={b:set().union(*(x[3] for x in finish if x[2]==b)) for b in range(1<<len(E))}
  bad={(s<<len(E))|b for b in Q for s in range(N) if s not in Q[b]}
  F=tab(E+Z,bad);out={}
  for L,D,b,reach,cert,V in finish:
   out=X.vp(out,X.vm(F,cert))
   for s in reach:out=X.vp(out,special(L+eq(Z,s),E+Z,(s<<len(E))|b,bad,len(E)+d))
  assert X.calc(out)==F;counts[1]+=1
  return Z,Q,F,out
 Z,Q,F,certificate=rec(0,-1,());assert all(v==0 for v in Z)
 ans=0 in Q[0];assert X.calc(certificate)==(R.zero if ans else R.one)
 return ans,d,*counts
fixtures=[(2,[[(1,0)],[(2,0)],[(3,1)]]),(2,[[(1,0)],[(2,0)],[(3,0)]]),(2,[[(1,0)],[(1,1)],[(2,0)],[(3,1)]])]
for n,C in fixtures:print('fixture',tests(n,C))
r=random.Random(2117);tot=[0]*5
for j in range(30):
 n=2;C=[[(r.randrange(4),r.randrange(2)) for _ in range(r.randrange(0,3))] for i in range(r.randrange(1,5))]
 b=any(all(any((x&v).bit_count()%2==q for v,q in c) for c in C) for x in range(1<<n));z=tests(n,C);assert b==z[0];tot=[x+y for x,y in zip(tot,z)]
print('30 random controls: SAT/total defect/merges/unions/binds',tot)
