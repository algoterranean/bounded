"""Exact Boolean monomial interpolation, pivot corrections, finite hybrid/teacher controls.
No actual circuit-hardness experiment; historical marked raw Val used for local truth/witness."""
from itertools import combinations,product
from fractions import Fraction as F
from pathlib import Path
import random,sys,importlib.util,hashlib
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw2119',p)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(2119)
def monomials(L,r):
 return [sum(1<<j for j in S) for k in range(min(L,r-1)+1) for S in combinations(range(L),k)]
def evrow(x,mons):
 return sum(1<<i for i,S in enumerate(mons) if x&S==S)
def dot(a,b):return (a&b).bit_count()&1
def solve(A,t):
 D={}
 for row,b in zip(A,t):
  while row:
   k=row.bit_length()-1
   if k not in D:D[k]=(row,b);break
   a,c=D[k];row^=a;b^=c
  if not row:assert b==0
 x=0
 for j,(row,b) in sorted(D.items()):
  if dot(row,x)!=b:x|=1<<j
 assert all(dot(a,x)==b for a,b in zip(A,t))
 return x,set(D)
def sep_polys(pts,mons):
 pos={a:i for i,a in enumerate(mons)}
 out=[]
 for j,x in enumerate(pts):
  pol={0}
  for l,y in enumerate(pts):
   if l==j:continue
   b=(x^y)&(-(x^y));assert b
   # Squarefree Boolean monomial products; char2 cancellations.
   fac=[b] if x&b else [0,b]
   tmp=set()
   for a in pol:
    for z in fac:
     m=a|z
     if m in tmp:tmp.remove(m)
     else:tmp.add(m)
   pol=tmp
  out.append(sum(1<<pos[a] for a in pol))
 return out
ranks=pivots=raw_checks=0
for _ in range(750):
 L=rng.randrange(1,10);r=rng.randrange(1,6);k=rng.randrange(1,min(r,2**L)+1)
 pts=rng.sample(range(2**L),k)
 M=monomials(L,r);A=[evrow(x,M) for x in pts]
 iso=sep_polys(pts,M)
 assert all(dot(a,v)==(i==j) for i,a in enumerate(A) for j,v in enumerate(iso))
 c=rng.randrange(1<<len(M));b=[rng.randrange(2) for _ in pts]
 delta,J=solve(A,[t^dot(a,c) for a,t in zip(A,b)])
 assert len(J)==k and all(dot(a,c^delta)==t for a,t in zip(A,b))
 ranks+=1;pivots+=len(J)
def witnesses(Fraw):
 C=raw.parse(Fraw);assert C is not None
 return [raw.mark(x) for x in product((0,1),repeat=raw.width(C)) if raw.verify(Fraw,raw.mark(x))]
pool=list(dict.fromkeys([raw.encode(()),raw.encode(((),))]+[raw.encode(c) for v in range(3) for b in (0,1) for c in [(((v,b),),),(((v,b),),((v,1-b),))]]))
def key(Fraw):
 # self-delimiting integer, never collide on length or leading zero bits
 return (1<<len(Fraw))|sum(x<<i for i,x in enumerate(Fraw))
L=max(key(x).bit_length() for x in pool)
assert len({key(x) for x in pool})==len(pool)
M=monomials(L,3)
for Fs in combinations(pool,3):
 pts=[key(Fraw) for Fraw in Fs];A=[evrow(x,M) for x in pts];iso=sep_polys(pts,M)
 assert all(dot(a,v)==(i==j) for i,a in enumerate(A) for j,v in enumerate(iso))
 c=rng.randrange(1<<len(M));b=[int(bool(witnesses(Fraw))) for Fraw in Fs]
 delta,J=solve(A,[t^dot(a,c) for a,t in zip(A,b)])
 assert len(J)==3 and all(dot(a,c^delta)==t for a,t in zip(A,b));raw_checks+=1
# Adaptive finite teacher with small key dictionary (not full literal key encoding).
# Query depends on previous actual marked witnesses and signs, not coefficients.
wits={Fraw:witnesses(Fraw) for Fraw in pool[:8]}
game_count=game_vectors=correct=0
for game in range(100):
 r=rng.randrange(1,4);L=3;M=monomials(L,r);qs=len(M)
 Fs=rng.sample(list(wits),8)
 def run(c=None):
  path=[];seen={}
  for i in range(r):
   x=int.from_bytes(hashlib.sha256(repr((game,path)).encode()).digest()[:3],'big')%8
   Fraw=Fs[x];true=int(bool(wits[Fraw]))
   if c is not None and dot(evrow(x,M),c)!=true:return None
   v=wits[Fraw][0] if true else None
   if true:assert raw.verify(Fraw,v)
   seen[x]=true;path.append((x,true,v))
  return path,seen
 path,seen=run();A=[evrow(x,M) for x in seen];b=list(seen.values())
 c=rng.randrange(1<<qs);delta,J=solve(A,[t^dot(a,c) for a,t in zip(A,b)])
 assert len(J)==len(seen) and run(c^delta)==(path,seen)
 n=0
 for c in range(1<<qs):
  if run(c) is not None:n+=1
 assert F(n,1<<qs)>=F(1,1<<r)
 game_count+=1;game_vectors+=1<<qs;correct+=n
# Exact hybrid discrepancy identity over finite seed-local NP tables.
# Here arbitrary Boolean maps stand for charged predicates; no hardness claim.
hybrids=0
for _ in range(2000):
 n=rng.randrange(1,20)
 B0=[rng.randrange(2) for _ in range(n)];B1=[rng.randrange(2) for _ in range(n)];h=[rng.randrange(2) for _ in range(n)]
 real=F(sum((B1[i] if h[i] else B0[i]) for i in range(n)),n)
 rnd=F(sum(B0)+sum(B1),2*n)
 D0=F(sum(x*y for x,y in zip(B0,h)),n)-F(sum(B0),2*n)
 D1=F(sum(x*y for x,y in zip(B1,h)),n)-F(sum(B1),2*n)
 assert real-rnd==D1-D0 and abs(real-rnd)<=2*max(abs(D0),abs(D1))
 hybrids+=1
print('interpolation matrices',ranks,'pivots',pivots,'actual marked key triples',raw_checks)
print('adaptive teacher contexts',game_count,'uniform coefficient vectors',game_vectors,'truthful paths',correct,'hybrid identities',hybrids)
# Replicated pivot avoidance with arbitrary menu values on touched nonpivot blocks.
# Toy menus deliberately nonlinear in their own bit and block seed; actual native menu projection not claimed.
leak_cases=leak_pivots=0
for _ in range(500):
 L=rng.randrange(1,6);r=rng.randrange(1,4);k=rng.randrange(1,min(r,2**L)+1);ell=rng.randrange(0,7)
 M=monomials(L,r);q=len(M);B=ell+1;N=q*B;pts=rng.sample(range(1<<L),k)
 A=[evrow(x,M) for x in pts]
 _,J0=solve(A,[0]*k)
 T=set(rng.sample(range(N),min(ell,N)))
 J={j:next(j*B+t for t in range(B) if j*B+t not in T) for j in J0}
 c=rng.randrange(1<<N);seeds=[rng.randrange(10000) for a in range(N)]
 vals={a:hashlib.sha256(repr((seeds[a],(c>>a)&1)).encode()).hexdigest() for a in T}
 def expand(row):
  return sum(((1<<B)-1)<<(j*B) for j in range(q) if row>>j&1)
 AR=[expand(row) for row in A];b=[rng.randrange(2) for _ in pts]
 delta,J0b=solve([sum(1<<j for j,a in J.items() if row>>a&1) for row in AR],[t^dot(row,c) for row,t in zip(AR,b)])
 assert len(J0b)==k
 actual_delta=sum(1<<a for j,a in J.items() if delta>>j&1)
 c2=c^actual_delta
 assert not any(actual_delta>>a&1 for a in T) and all(dot(row,c2)==t for row,t in zip(AR,b))
 assert all(hashlib.sha256(repr((seeds[a],(c2>>a)&1)).encode()).hexdigest()==v for a,v in vals.items())
 leak_cases+=1;leak_pivots+=len(J)
print('replicated menu pivot cases',leak_cases,'unobserved pivots',leak_pivots)
