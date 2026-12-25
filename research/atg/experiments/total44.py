"""Local regressions for the Cycle 44--47 proofs. No model claims are mechanized here."""
from itertools import product

def install(policy, tests, keys=(), replies=()):
    """Idealized prefix with stable keys. Return terminal obligation indices."""
    j=len(keys)
    branch=sum(b<<i for i,b in enumerate(replies))
    if j==3:
        return keys,replies,tests[branch]
    k=policy[(1<<j)-1+branch]
    if k in keys:
        return install(policy,tests,keys+(k,),replies+(replies[keys.index(k)],))
    ff,rr,requested=install(policy,tests,keys+(k,),replies+(0,))
    if all(ff[i]!=k for i in requested):
        return ff,rr,requested
    return install(policy,tests,keys+(k,),replies+(1,))

count=0
for policy in product(range(2),repeat=7):
    for mask in range(256):
        # Generate all choices between two eligibility tests per final response.
        tests=[tuple(i for i in range(3) if ((mask>>a)&1)==((a+i)&1)) for a in range(8)]
        f,r,requests=install(policy,tests)
        assert all(r[i] for i in requests)
        for i in range(3):
            assert f[i]==policy[(1<<i)-1+sum(r[h]<<h for h in range(i))]
            assert r[i]==r[f.index(f[i])]
        count+=1
print("rollback",count)

# G/cycle44
from itertools import product
from collections import Counter
n=0
for a in product(range(4),repeat=4):
 for b in product(range(2),repeat=4):
  span={0}
  for i in range(4):
   if b[i]: span|={s^a[i] for s in span}
  free=[i for i in range(4) if not b[i] and a[i] in span]
  counts=Counter()
  for x in range(16):
   t=0
   for i in range(4):
    if x>>i&1:t^=a[i]
   counts[t,tuple(x>>i&1 for i in free)]+=1
  for t in {k[0] for k in counts}:
   assert len({counts[t,z] for z in product(range(2),repeat=len(free))})==1
  n+=1
print(n)

# E/cycle44
from itertools import product
cnt=0
for keys in product(range(-1,4),repeat=4):
    words=[(k,0) for k in keys]+[(k,1) for k in range(4)]
    swaps=[]
    for i in range(1,8):
        for j in range(i,0,-1):
            if words[j-1]>words[j]:
                swaps.append((j-1,j))
                words[j-1],words[j]=words[j],words[j-1]
    hits=[i>0 and tag==1 and words[i-1]==(k,0) for i,(k,tag) in enumerate(words)]
    for i,j in reversed(swaps):hits[i],hits[j]=hits[j],hits[i]
    assert hits[4:]==[k in keys for k in range(4)]
    cnt+=1
print(cnt)

# X/cycle44
from itertools import product
from math import comb
checked=0
for t in range(1,9):
    for k in range(1,t+1):
        nodes=set()
        for answers in product(range(2), repeat=t):
            if sum(answers)>=k: continue
            for j in range(t):
                nodes.add(answers[:j])
        assert len(nodes)==sum(comb(t,i) for i in range(1,k+1))
        checked+=1
print("X44 path counts",checked)

# D/cycle44
from itertools import product
count=0
for c in product((0,0,1,-1),repeat=6):
    h=sum(abs(x) for x in c)
    scores=[sum(u*v for u,v in zip(c,y)) for y in product((-1,1),repeat=6)]
    assert sum(s**4 for s in scores)==64*(3*h*h-2*h)
    count+=1
print(count)

# A/cycle44
from itertools import product
count=0
for first in range(4):
    other=[i for i in range(4) if i!=first]
    for plan in product(other,repeat=2):
        leaves={}
        for s in product(range(2),repeat=4):
            j=plan[s[first]]
            leaves.setdefault((s[first],s[j]),set()).add(tuple(s[i] for i in other if i!=j))
        assert len(leaves)==4 and all(len(h)==4 for h in leaves.values())
        count+=1
print(count)

# E/cycle46
from itertools import product
for n in range(1,12):
    for x in product(range(2),repeat=n):
        a=sum(x.count(z) for z in (0,1) if x.count(z)>=2)
        assert 2*(n-len(set(x)))>=a
print('4094 words')

# D/cycle46
for a in range(20,41):
    for b in range(20,a+1):
        for u in range(61):
            assert 4*(b-20)*(20+a-u-b)<=max(0,a-u)**2

print('D46 quadratic maximum',sum(61*(a-19) for a in range(20,41)))

# A47
from itertools import product
for a in range(20,41):
    for b in range(20,a+1):
        for u in range(61):
            assert 4*(b-20)*(20+a-u-b)<=max(0,a-u)**2
count=0
for x in product(range(2),repeat=6):
    for y in product(range(2),repeat=6):
        for i,j in product(range(6),repeat=2):
            z=[x[(k+i)%6]^y[(k+j)%6] for k in range(6)]
            assert sum(z)%2==(sum(x)+sum(y))%2
            count+=1
print(count)
