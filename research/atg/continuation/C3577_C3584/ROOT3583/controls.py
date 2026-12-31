from pathlib import Path
from itertools import product
import sys,random
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
p=N.parse(E,5);assert p
def gate(f,k):
 return [[(k,True),(k,False)]]+[[(k,False)]+list(c) for c in f]+[[(k,True),(i,False)] for i in range(k)]
def sat(f,x):
 return all(any(bool(x[i])==bool(b) for i,b in c) for c in f)
rng=random.Random(3583);counts={'formulas':0,'satisfying_original':0,'canonical':0,'rejected':0,'unique_Z':0}
for k in range(1,5):
 for _ in range(40):
  f=[[(rng.randrange(k),bool(rng.randrange(2))) for j in range(rng.randrange(4))]for i in range(rng.randrange(6))]
  # Include each source variable by a tautology, preserving all assignment counts.
  f += [[(i,True),(i,False)] for i in range(k)]
  F=N.encode_formula(f);G=N.encode_formula(gate(f,k))
  s=sum(sat(f,x) for x in product((0,1),repeat=k))
  assert sum(N.raw_verify(F,x)for x in product((0,1),repeat=k))==s
  M=N.Machine(G,5,1,lambda z,a,w:p[1][N.scan_index(z,a,w)])
  h=[Q.snap(M)];M.step();h.append(Q.snap(M));assert M.s==1
  zs=set();accepted=0
  for a in product((0,1),repeat=k+1):
   rec=Q.build(E,G,h,1,a);good=Q.check_q(E,Q.mark(G),Q.mark((1,)),Q.mark(()),rec,p)
   expected=(sat(f,a[:-1]) if a[-1] else not any(a[:-1]))
   assert good==expected
   if good:
    accepted+=1;zs.add(bytes(rec.trace))
   else:counts['rejected']+=1
  assert accepted==s+1 and len(zs)==1
  counts['formulas']+=1;counts['satisfying_original']+=s;counts['canonical']+=accepted;counts['unique_Z']+=1
print('ROOT3583 actual exact gated fiber and packed canonical controls',counts)
