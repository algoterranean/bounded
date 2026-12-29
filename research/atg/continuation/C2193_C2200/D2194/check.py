"""Real old Q packet diagonal diagnostic and integer quotient-rank controls.
The finite one-query section is not a hypothetical full winning W transcript."""
from pathlib import Path
from fractions import Fraction as Rat
import itertools,random
P=Path(__file__).resolve().parents[2]
# Exact L2198 tagged raw compiler, without its standalone controls.
p=P/'C2193_C2200/L2198/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('cases=entries=guardchecks=0')[0],env)
Q,raw,tag,words,rank,normalize=(env[k] for k in ('Q','raw','tag','words','rank','normalize'))
N=Q.P.N
scans=list(itertools.product(range(4),itertools.product(range(3),repeat=5)))
# Same fixed legal 1-state immediate YES table for every tagged input.
# Motion and writes leave tape unchanged. Actual source q=1 means YES dest=1.
rows=[N.Row(1,tuple(w)+(1,)+(1,)*5) for _,w in scans]
E=N.serialize(rows,1,5)
parsed=N.parse(E,5);assert parsed is not None
u=Q.mark((1,))
packets=entries=total_size=0
for core in [(),(((0,1),),),(((0,1),(1,1)),((0,1),(1,0)))]:
 G=bytes(normalize(bytes(raw.encode(core)),count=False)[0])
 a=next(x for x in words(raw.width(raw.parse(G))) if Q.val(G,raw.mark(x)))
 for m in (2,3,4):
  S=words(m);F=[tag(G,s) for s in S];Z=[]
  for f,t in zip(F,S):
   rF=Q.unmark(f);w=raw.mark(a+t+(0,))
   M=N.Machine(rF,5,1,lambda s,ac,wc:parsed[1][N.scan_index(s,ac,wc)])
   H=[Q.P.snap(M)];M.step();H.append(Q.P.snap(M))
   c=Q.P.build(E,rF,H,1,Q.unmark(w))
   z=Q.packet(c)
   assert Q.qcheck(E,u,f,w,z,parsed)
   Z.append(z);packets+=1;total_size+=len(z)
  mat=[]
  for f in F:
   line=[]
   for z in Z:
    rec=Q.decode(E,f,u,z,parsed)
    assert rec is not None and rec.t==1
    b=Q.val(f,rec.assignment)
    assert Q.qcheck(E,u,f,raw.mark(a),z,parsed)==b
    line.append(Rat(int(b),2));entries+=1
   mat.append(line)
  assert all(mat[i][j]==Rat(int(i==j),2) for i in range(len(S)) for j in range(len(S)))
  assert rank(mat)==len(S)
print('actual old Q tag-section packets',packets,'cross accepted/Val entries',entries,'total packet bits',total_size)
# Exact and approximate modular lifts, quotient stripping and bounded-height
# block tradeoff; all exact rational Gaussian elimination.
rng=random.Random(2194);cases=0
for n in (2,4,8,16):
 for _ in range(12):
  K=[[Rat(rng.randrange(-8,9)) for j in range(n)] for i in range(n)]
  D=[[Rat(int(i==j),2)+Rat(rng.randrange(-1,2),32*n) for j in range(n)] for i in range(n)]
  A=[[K[i][j]+D[i][j] for j in range(n)] for i in range(n)]
  assert rank(D)==n and rank(A)+rank(K)>=n
  exact=[[2*K[i][j]+int(i==j) for j in range(n)] for i in range(n)]
  assert rank(exact)==n
  cases+=1
# G-style approximate dyadic rank-one blocks require a full-rank-like
# integer quotient; no entrywise normalization can preserve rank.
for n in (4,8,16):
 L=n.bit_length()+4
 for B in (2,4,n):
  A=[[Rat(2)**(L*((i%B)-(j%B))-1) if i//B==j//B else Rat(0)
     for j in range(n)] for i in range(n)]
  K=[[Rat(round(A[i][j]-Rat(int(i==j),2))) for j in range(n)] for i in range(n)]
  D=[[A[i][j]-K[i][j] for j in range(n)] for i in range(n)]
  assert all(abs(D[i][j]-Rat(int(i==j),2))<=Rat(1,16*n) for i in range(n) for j in range(n))
  assert rank(D)==n and rank(K)>=n-rank(A)
  assert rank(A)==(n+B-1)//B
  cases+=1
print('exact parity and approximate quotient rank controls',cases)
# Actual protocol leaf factor: equality protocol Alice sends full tag;
# Bob returns half iff matches. N one-sided row rectangles, rank N.
for m in range(1,6):
 S=words(m);n=len(S)
 A=[[sum(Rat(int(s==l)*int(t==l),2) for l in S) for t in S] for s in S]
 assert rank(A)==n
print('explicit tag communication factorization controls',5)
