from itertools import product
# Fixed finite chains of actual polynomial growth, compare exact bit-length
# budgets. Avoid impractical integer powers by using modest lengths.
checks=0
for N in range(1,9):
 for K in range(1,5):
  for ds in [(),(1,),(2,),(2,3),(3,2),(1,2,3),(4,1,2)]:
   s=2**(K*N); budget=K
   for d in ds:
    s=(s+2)**d;budget=(budget+2)*d
    assert s<=2**(budget*N)
    checks+=1
   assert s.bit_length()<=budget*N+1
   for m in range(budget+1,budget+5): assert budget*m+1<=m*m
print(checks,'exact physical bitlength growth checks')
# True ordinary exhaustive truth table can be represented by DNF; gate cap
# n^|u| (for |u|=2^N) pays for every n≤K*N eventually.
checks=0
for K in range(1,13):
 for N in range(10,15):
  for n in range(2,K*N+1):
   assert n*(1<<n)+1 < pow(n,1<<N)
   checks+=1
print(checks,'paid internal degree / actual truth table upper bounds')
# Explicit unpadded exhaustive witness vs polynomial clock: all tiny raw
# CNF lists of 0..3 clauses from signed literals on 3 variables.
clauses=[(),(1,),(-1,),(2,),(-2,),(3,),(-3,),(1,-2),(2,3),(-2,-3)]
checks=0
for nc in range(4):
 for F in product(clauses,repeat=nc):
  def val(x): return all(any(x[abs(l)-1]==(l>0) for l in c) for c in F)
  trace=[]
  for x in product((False,True),repeat=3):
   trace.append((x,val(x)))
   if trace[-1][1]: break
  out=trace[-1][1];z=trace[-1][0] if out else (False,)*3
  for w in product((False,True),repeat=3):
   assert not ((not out and val(w)) or (out and not val(z)))
   checks+=1
print(checks,'actual finite exhaustive decision and polarity counterexamples')
