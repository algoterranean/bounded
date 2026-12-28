from itertools import product
# A deterministic oracle machine's query depends on preceding transcript bits.
# Each node has one actual oracle answer. YES may be certified only when true; NO always allowed.
checks=0
for depth in range(1,4):
 nodes=(1<<depth)-1
 for answers in product((0,1),repeat=nodes):
  actual=[];q=0
  for _ in range(depth):
   a=answers[q];actual.append(a);q=2*q+1+a
  legal=[]
  for trial in product((0,1),repeat=depth):
   q=0;ok=True
   for a in trial:
    if a and not answers[q]:ok=False;break
    q=2*q+1+a
   if ok:legal.append(trial)
  assert max(legal)==tuple(actual)
  lexfirst=min(tuple(1-a for a in t) for t in legal)
  assert tuple(1-a for a in lexfirst)==tuple(actual)
  checks+=1
print('adaptive lex oracle transcript controls',checks)
checks=0
for n in range(2,14):
 for middle in product((0,1),repeat=n-2):
  a=(1,*middle,0);l=0;r=n-1
  while r-l>1:
   j=(l+r)//2
   if a[j]:l=j
   else:r=j
  assert r==l+1 and a[l] and not a[r];checks+=1
print('arbitrary induction endpoint bisection controls',checks)
checks=0
for L in range(9):
 for x in range(1<<L):
  n=(1<<L)+x
  b=bin(n)[2:];assert len(b)==L+1 and int(b[1:] or '0',2)==x
  for j in range(len(b)):assert int(b[j])==(n>>(len(b)-j-1)&1);checks+=1
print('unary compact input/bit controls',checks)
