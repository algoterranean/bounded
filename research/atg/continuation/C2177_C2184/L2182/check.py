"""Actual packed native Q, canonical fixed keys selected by real penultimate state.
Finite parity diagnostic; not a native implementation of general NP evaluator."""
from pathlib import Path
import itertools,sys,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
# Reuse exact historical conservative normalizer definitions without running
# its separate long prior fixture suite.
p=root/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize']
F=bytes(raw.encode(())); empty=bytes(raw.mark(()))
keys=[bytes(raw.encode(tuple(sorted((((0,b),(1,0)),((0,b),(1,1))))))) for b in (0,1)]
assert keys[0]!=keys[1] and F not in keys
for K in [F]+keys:assert bytes(normalize(K,count=False)[0])==K
for b,K in enumerate(keys):assert Q.val(K,raw.mark((b,0)))
def machine(bits):
 m=len(bits);q=2*(m+1)
 T=[]
 for s in range(q):
  i,b=divmod(s,2)
  dest=2*(i+1)+(b^bits[i]) if i<m else q
  T.extend([N.Row(dest,(0,0,0,0,0,1,1,1,1,1,1))]*972)
 return N.serialize(T,q,5)
def run(E,F,U,a):
 ep=N.parse(E,5);q,rows=ep;f=Q.unmark(F)
 M=N.Machine(f,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:M.step();R.append(P.snap(M))
 c=P.build(E,f,R,len(Q.unmark(U)),Q.unmark(a))
 z=bytes(Q.packet(c));assert Q.qcheck(E,U,F,a,z,ep)
 return z,c,q,R
def bit(E,F,U,z):
 c=Q.decode(E,F,U,z);T=c.t;q=c.q
 header=(q+2)*N.width(q)
 stride=q+2+len(Q.unmark(F))+2+15*(T+1)
 s=P.unhot(c.trace[header+(T-1)*stride:header+(T-1)*stride+q+2])
 assert s in (q-2,q-1)
 return s%2
cases=0;physical=packed=0
for m in range(1,5):
 for x in itertools.product((0,1),repeat=m):
  E=machine(x);U=Q.mark((1,)*m)
  z,c,q,R=run(E,F,U,empty)
  b=bit(E,F,U,z);assert b==sum(x)%2 and b==R[-2][1]%2
  K=keys[b];a=raw.mark((b,0));z2,c2,_,_=run(E,K,U,a)
  assert c.yes and c2.yes
  cases+=1;physical+=c.t+c2.t;packed+=len(z)+len(z2)
print('canonical keys',len(keys)+1,'actual passing packets',2*cases,'steps',physical,'packed bits',packed,'history-selected distinct key cases',cases)
