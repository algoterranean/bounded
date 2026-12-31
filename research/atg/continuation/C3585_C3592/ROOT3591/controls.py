from pathlib import Path
from itertools import product
import random,sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
p=N.parse(E,5);assert p
rng=random.Random(3591)
def sat(f,x):
 return all(any(bool(x[i])==bool(b) for i,b in c) for c in f)
def gate(f,k):
 return [[(0,True),(0,False)]]+[[(0,False)]+[(i+1,b)for i,b in c]for c in f]+[[(0,True),(i,False)]for i in range(1,k+1)]
def qcheck(G,assigns):
 M=N.Machine(G,5,1,lambda z,a,w:p[1][N.scan_index(z,a,w)])
 h=[Q.snap(M)];M.step();h.append(Q.snap(M));assert M.s==1
 zs=set()
 for a in assigns:
  rec=Q.build(E,G,h,1,a);good=Q.check_q(E,Q.mark(G),Q.mark((1,)),Q.mark(()),rec,p)
  assert good==N.raw_verify(G,a)
  if good:zs.add(bytes(rec.trace))
 assert len(zs)==1
 return len(assigns)
cases=vals=checks=0
for _ in range(32):
 r=3; k=r+1+2*r # answer bits, result bit, 2 witness bits/query
 F=[]
 tables={}
 for i in range(r):
  for pref in product((0,1),repeat=i):
   # random finite query predicate on two witness bits
   allowed={w for w in product((0,1),repeat=2) if rng.randrange(2)}
   tables[i,pref]=allowed
   for w in product((0,1),repeat=2):
    if w not in allowed:
     F.append([(j,not b)for j,b in enumerate(pref)]+[(i,False)]+[(r+1+2*i+j,not b)for j,b in enumerate(w)])
 out={a:rng.randrange(2) for a in product((0,1),repeat=r)}
 for a,b in out.items():F.append([(j,not v)for j,v in enumerate(a)]+[(r,bool(b))])
 true=[]
 for i in range(r):true.append(int(bool(tables[i,tuple(true)])))
 H=gate(F,k);G=N.encode_formula(H)
 answers=[]
 for a in product((0,1),repeat=k+1):
  ok=N.raw_verify(G,a);assert ok==sat(H,a)
  if ok:answers.append(a)
  vals+=1
 assert answers and answers[0]==(0,)*(k+1)
 z,*rest=max(answers)
 assert z==1 and rest[:r]==true and rest[r]==out[tuple(true)]
 checks+=qcheck(G,[answers[0],max(answers),tuple([0]+[1]*k)])
 cases+=1
unique=0
for z in (0,1):
 for w in product((0,1),repeat=3):
  target=(z,)+w
  F=[[(i,bool(b))]for i,b in enumerate(target)]
  G=N.encode_formula(F)
  got=[a for a in product((0,1),repeat=4) if N.raw_verify(G,a)]
  assert got==[target]
  checks+=qcheck(G,[target,tuple(1-b for b in target)])
  unique+=1
print('ROOT3591 actual raw Val / canonical physical Q',cases,'adaptive transcripts;',vals,'Val evaluations;',unique,'unique positive fibers;',checks,'packed Q checks')
