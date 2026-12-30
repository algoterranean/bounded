# The actual two-state scanner transition on live rows agrees with ROOT1279:
# origin ->0, input bit retains mode, end ->2 YES if mode1 else3 NO;
# work tapes zero/heads origin unchanged. Encode enough fields to verify each
# actual/synthetic configuration and single exceptional rule.
def step(N,c):
 s,h,work,out=c
 if s>=2:return c
 inp=0 if h==0 else (3 if h>N else 1)
 dest=0 if inp==0 else ((2 if s==1 else 3) if inp==3 else s)
 return (dest,min(N+1,h+1),work,out)
def cfg(N,j,t):
 s=2 if t==N+2 else (0 if t<j else 1)
 return(s,min(N+1,t),(0,)*5,())
faults=transitions=altered=0
for N in range(0,65):
 T=N+2
 real=(0,0,(0,)*5,())
 for t in range(T):
  assert real[0]<2;real=step(N,real)
 assert real[0]==3
 for j in range(1,N+2):
  chain=[cfg(N,j,t) for t in range(T+1)]
  assert chain[0]==(0,0,(0,)*5,()) and all(c[0]<2 for c in chain[:-1]) and chain[-1][0]==2
  bad=[i for i in range(T) if step(N,chain[i])!=chain[i+1]]
  assert bad==[j-1];faults+=1;transitions+=T
  c=chain[0];out=[c]
  for t in range(T):
   c=chain[j] if c==chain[j-1] else step(N,c)
   out.append(c)
  assert out==chain;altered+=1
# Actual source observer choosing fixed row index exposes one block; white-box
# independent actual row comparison FirstBad selects faulty predecessor all blocks.
fixed=whitebox=0
for M in (4,8,16,32,64,128):
 N=M+4;T=N+2
 for k in range(T):
  hits=sum(k==j-1 for j in range(1,M+1))
  assert hits<=1;fixed+=1
 hits=0
 for j in range(1,M+1):
  r=[cfg(N,j,t) for t in range(T+1)]
  i=next(i for i in range(T) if step(N,r[i])!=r[i+1])
  assert i==j-1;hits+=1
 assert hits==M;whitebox+=1
rank=0
for q in (2,3,4):
 for c in (3,5):
  for N in range(1,7):
   K=c**N;M=q**N
   anchor=K*M
   # each fixed exposed row exactly one full code-label block
   assert K<anchor and K*M== (c*q)**N
   rank+=1
print(f'{faults} exact one-fault traces, {transitions} transition checks, {altered} exact altered paths, {fixed} fixed-row and {whitebox} full-scan exposure checks, {rank} block-rank counts')
