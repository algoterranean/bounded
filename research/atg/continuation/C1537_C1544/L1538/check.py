from itertools import product,combinations
# Actual self-delimiting encoding: unary bit-length then binary word.
def code(x):
 b=bin(x)[2:];return '1'*len(b)+'0'+b
def read(s,i):
 j=s.index('0',i);n=j-i
 assert n>0 and len(s)>=j+1+n
 return int(s[j+1:j+1+n],2),j+1+n
encs=0
for m in [64,128,256,512,1024,2048,4096]:
 d=max(0,int(m**(1/3))-1)
 lengths=[2**j*m+(m//3) for j in range(d+1)]
 payload='1'+code(d)+''.join(map(code,lengths))
 if len(payload)>m:continue
 n=int(payload+'0'*(m-len(payload)),2)
 s=bin(n)[2:];assert len(s)==m
 q,i=read(s,1);assert q==d
 for j in range(q+1):
  l,i=read(s,i); assert l==lengths[j] and 2**j*m<=l<=2**(j+1)*m
  # Header sizes may include output bit indices of polynomial unary n.
  if j>=2:
   header=code(5)+code(n)+code(n//2)
   assert len(header)<=l
  encs+=1
# Exhaustive tiny global error budgets under an arbitrary header.
# e.g. length 3, prefix length 1 => header cell size4, ≤1 global
# error implies majority correct within every header.
majority=0
for ell in range(2,5):
 N=2**ell
 for b in range(0,ell):
  cell=2**(ell-b)
  E=min(2, (cell-1)//2)
  for sz in range(E+1):
   for err in combinations(range(N),sz):
    L=set(err)
    for pre in range(2**b):
     words=range(pre*cell,(pre+1)*cell)
     assert sum(w in L for w in words)*2<cell
     majority+=1
# Exact inequalities for oracle robust window: for fixed c and sufficiently
# large N, c*N^(3/2)<N^2, so all S queries of length <=2^(c*ell)
# are shorter than next scheduled 2^(N^2). Use square N for integer bound.
windows=0
for c in range(1,31):
 for root in range(c+1,c+12):
  N=root*root;ell=N*root
  assert c*ell<N*N
  windows+=1
print('actual length-header padded indices',encs,'adversarial padding-majority controls',majority,'sparse access-window bounds',windows)
