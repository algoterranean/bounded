import itertools, random
from fractions import Fraction
rng=random.Random(2087)
count=0;cells=0;patterns=0
for k in range(1,7):
 for trial in range(100):
  n=64
  H=[rng.randrange(2) for _ in range(n)]
  B=[[rng.randrange(2) for _ in range(n)] for _ in range(k)]
  def m(S):return [all(B[j][i] for j in S) for i in range(n)]
  def delta(E):return Fraction(sum((2*H[i]-1) for i in range(n) if E[i]),2*n)
  Is=[m([j for j in range(k) if (mask>>j)&1]) for mask in range(1<<k)]
  eta=max(abs(delta(X)) for X in Is)
  # Check all cell indicator expansions exactly on every seed.
  for bits in itertools.product((0,1),repeat=k):
   pos=[j for j,b in enumerate(bits) if b];neg=[j for j,b in enumerate(bits) if not b]
   E=[all(B[j][i]==bits[j] for j in range(k)) for i in range(n)]
   rhs=0
   for mask in range(1<<len(neg)):
    val=delta(m(pos+[neg[t] for t in range(len(neg)) if (mask>>t)&1]))
    rhs+=(-1 if mask.bit_count()%2 else 1)*val
   assert rhs==delta(E)
   # stronger fixed-pattern P minus P∧Q: Q is union of negative bad events
   P=m(pos);Q=[any(B[j][i] for j in neg) for i in range(n)]
   assert delta(E)==delta(P)-delta([a and b for a,b in zip(P,Q)])
   cells+=1
  # Arbitrary Boolean event and target masks on k facts.
  labels=[sum(B[j][i]<<j for j in range(k)) for i in range(n)]
  fn=[rng.randrange(2) for _ in range(1<<k)]
  E=[bool(fn[l]) for l in labels]
  assert abs(delta(E))<=3**k*eta
  target=[rng.randrange(2) for _ in range(1<<k)]
  ep=[E[i] and target[labels[i]] for i in range(n)]
  en=[E[i] and not target[labels[i]] for i in range(n)]
  correct=Fraction(sum(E[i] and H[i]==target[labels[i]] for i in range(n)),n)
  assert correct==Fraction(sum(E),2*n)+delta(ep)-delta(en)
  assert abs(correct-Fraction(sum(E),2*n))<=2*3**k*eta
  patterns+=1;count+=1
print('fixed Boolean mask trials',count,'exact cell expansions/fixed-pattern identities',cells,'correcteligible bounds',patterns)
# Rate-threshold comparisons symbolic/exact; check log g(m_i) vs prior log m_i.
checks=0
for k in range(2,10):
 for r in range(1,8):
  E=[k*(2*k)**i for i in range(r+1)]
  G=[(2*k)**i for i in range(r)]
  for i in range(r):
   assert k*G[i]==E[i]
   if i:assert G[i]==2*E[i-1]
   assert E[i+1]==2*k*E[i]
   checks+=1
print('exact finite delay exponent identities',checks)
