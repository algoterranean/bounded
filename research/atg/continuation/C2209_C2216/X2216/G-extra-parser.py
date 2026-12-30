"""Independent gate-level parser replay; no full raw CNF on each input."""
from pathlib import Path
from itertools import product
import random
p=Path(__file__).resolve().parent.parent/'ROOT2215/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser=map(env.get,('Q','N','parser'))
env['Circuit'].emit=lambda self,o: () # gate-only stress; actual emitted CNF separately role-tested
count=0
for T in range(4):
 for m in range(4):
  c,F,v,o=parser(T,m)
  for z in product(range(8),repeat=T):
   b=tuple((t>>i)&1 for t in z for i in (2,1,0))
   for w in product((0,1),repeat=m):
    a=c.assignment(b+w+(1,0,0,0,0,0))
    assert a[v]==Q.val(bytes(Q.mark(b)),bytes(Q.mark(w)))
    count+=1
print('all token words T=0..3, assignment width=0..3',count)
rng=random.Random(2216);n=0;cache={}
for _ in range(40):
 m=rng.randrange(1,4)
 clauses=tuple(tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(0,3))) for __ in range(rng.randrange(0,3)))
 b=N.encode_formula(clauses);T=len(b)//3
 key=(T,m)
 if key not in cache:cache[key]=parser(*key)
 c,F,v,o=cache[key]
 for w in product((0,1),repeat=m):
  for z in (b,tuple(x^(i==len(b)//2) for i,x in enumerate(b))):
   a=c.assignment(z+w+(1,0,0,0,0,0))
   assert a[v]==Q.val(bytes(Q.mark(z)),bytes(Q.mark(w)))
   n+=1
print('random small legal/mutated raw pairs, all actual witness words',n,'parser classes',len(cache))
