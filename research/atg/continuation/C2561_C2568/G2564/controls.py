from itertools import product
from collections import deque
from random import Random
R=Random(2564)
checks=0; nodes=0
# Concrete epsilon-NFA graphs; prefix monitor reachability, not path enumeration.
for q in range(1,7):
  for _ in range(50):
    edges=[[(b,R.choice((None,0,1))) for b in range(q) if R.randrange(4)==0] for a in range(q)]
    finals={a for a in range(q) if R.randrange(3)==0}
    M=5
    def query(p,exact):
        todo=deque([(0,0)]); seen={(0,0)}
        while todo:
            a,l=todo.popleft()
            if a in finals and (l==len(p) if exact else l>=len(p)):
                return True
            for b,c in edges[a]:
                if c is None: nl=l
                else:
                    if l>=M or (exact and l>=len(p)):continue
                    if l<len(p) and c!=p[l]:continue
                    nl=l+1
                if (b,nl) not in seen:seen.add((b,nl));todo.append((b,nl))
        return False
    reference=sorted(w for j in range(M+1) for w in product((0,1),repeat=j) if query(w,True))
    def limited(p,r,k):
        if k==0:return [],0
        if not query(p,False):return [],1
        roots=[p] if query(p,True) else []
        if r==0:return roots,1
        l,lc=limited(p+(0,),r-1,k-len(roots))
        rr,rc=limited(p+(1,),r-1,k-len(roots)-len(l))
        return roots+l+rr,1+lc+rc
    for k in range(12):
        out,calls=limited((),M,k)
        assert out==reference[:k]
        assert len(out)==len(set(out))
        assert calls<=1+2*(M+1)*k
        checks+=1
        nodes+=calls
print("Actual epsilon-NFA distinct limited-output checks:",checks)
print("Total visited prefix nodes:",nodes)
# Marked unary positive units, actual bytes and dense width.
def posunits(v):
    return ''.join('000010'+'100'*(i+1)+'101001' for i in range(v))+'1'
checks=0
for v in range(13):
    raw=posunits(v)
    tokens=[raw[i:i+3] for i in range(0,len(raw)-1,3)]
    ix=0; lit=[]
    while ix<len(tokens):
        assert tokens[ix:ix+2]==['000','010'];ix+=2
        j=0
        while tokens[ix]=='100':j+=1;ix+=1
        assert tokens[ix:ix+2]==['101','001'];ix+=2
        lit.append(j-1)
    guesses=[w+(1,) for w in product((0,1),repeat=v)]
    verifies=[w for w in guesses if all(w[i] for i in lit)]
    assert verifies==[guesses[-1]]
    checks+=len(guesses)
print("Actual raw marked candidate rank checks:",checks)
checks=0
for B in range(2,50):
  for d in range(4,20):
    K0=3; r=d-K0; L=(B.bit_length()-1)*r; C=4
    for l in (0,L//2,L):
      for s in (0,(L-l)//C):
        j=L-l-C*s
        assert (B**K0)*(1<<l)*((1<<s)**C)*(1<<j)<=B**d
        checks+=1
print("Weighted advice-space-rank paid checks:",checks)
