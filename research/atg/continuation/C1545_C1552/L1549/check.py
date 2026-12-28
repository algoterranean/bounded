import itertools,math
# Finite oracle task scheduling surrogate with monotonically padded addresses.
def active(s,N):return N>=2**s
def c(s):return s+1
def d(s):return c(s)+4
def L(s,N):return (N+2)**d(s)
def encode(x):
 b=bin(x)[2:];return '1'*len(b)+'0'+b
def addr(s,N,a):
 raw='11'+encode(s)+encode(N)+encode(a)
 length=L(s,N)
 # Test canonical exact length symbolically to avoid huge test pads.
 assert len(raw)<length
 return raw,length
tasks=sorted((L(s,N),s,N) for N in range(2,25) for s in range(1,5) if active(s,N))
order=0;framing=0
for length,s,N in tasks:
 bound=(N+2)**c(s);assert bound<length
 for other,t,M in tasks:
  if other<=bound:
   assert (other,t,M)<(length,s,N);order+=1
 for a in range(7):
  raw,n=addr(s,N,a)
  assert n==length and raw.startswith('11');framing+=1
# Exhaustive single-step conditional success probability: random permutation
# completions with known partial matching, fresh uniform target. Fixed
# strategy queries unknown forward arguments in order, plus output check.
# Compare worst-case simple query strategy to proven loose bound.
exhaustive=0
for M in range(2,8):
 for hist in range(0,M-1):
  known=dict(zip(range(hist),range(hist)))
  rem=list(range(hist,M))
  perms=[]
  for p in itertools.permutations(rem):
   perms.append(dict(known,**{})|dict(zip(rem,p)))
  for q in range(1,min(3,M-hist)+1):
   # A deterministic strategy: query q remaining candidates, return
   # one if matches, otherwise a known candidate.
   good=0
   for pi in perms:
    for y in range(M):
     args=rem[:q]
     success=(y in known.values()) or any(pi[x]==y for x in args)
     good+=int(success)
   prob=good/(len(perms)*M)
   assert prob<=hist/M+q/(M-hist)+1e-12
   exhaustive+=1
# Exact arithmetic of history bound before large asymptotic exponents.
history=0
from fractions import Fraction
for n in range(8,81):
 for q in [1,n,2*n,n*n]:
  # restrict tiny n where k may not be feasible
  k=math.isqrt(1<<n)//(q+1)
  if not k:continue
  M=1<<n
  h=k*(q+1)
  assert h<M
  bound=Fraction(h,M)+Fraction(q+1,M-h)
  # for odd n use a slightly looser dyadic bound
  assert bound<=Fraction(3,1<<(n//2))
  history+=1
print('task dependency comparisons',order,'canonical address frame controls',framing)
print('exhaustive small permutation completion bounds',exhaustive,'history arithmetic controls',history)
