from itertools import product
import random
rng=random.Random(1450)
# Boolean polynomial as dictionary of (xmask,ymask) -> integer.
def add(*ps):
 d={}
 for p in ps:
  for k,v in p.items(): d[k]=d.get(k,0)+v
 return {k:v for k,v in d.items() if v}
def sc(p,v): return {k:a*v for k,a in p.items() if a*v}
def mul(a,b):
 return add(*[{(i|k,j|l):v*w} for (i,j),v in a.items() for (k,l),w in b.items()])
one={(0,0):1}
def var(x,y):return {(x,y):1}
rev=0
for _ in range(500):
 inp=[var(1,0),var(0,1),add(one,sc(var(1,0),-1))]
 ps=inp[:]; steps=[]
 for j in range(24):
  a=rng.randrange(len(ps))
  if rng.randrange(2):
   b=rng.randrange(len(ps)); c,d=rng.randrange(-2,3),rng.randrange(-2,3)
   steps.append((a,b,c,d)); ps.append(add(sc(ps[a],c),sc(ps[b],d)))
  else:
   v=var(0,1) if rng.randrange(3)==0 else var(2,0)
   steps.append((a,v));ps.append(mul(ps[a],v))
 w=[{} for p in ps]; w[-1]=one
 for i in range(len(ps)-1,len(inp)-1,-1):
  st=steps[i-len(inp)]
  if len(st)==2:
   a,v=st;w[a]=add(w[a],mul(w[i],v))
  else:
   a,b,c,d=st;w[a]=add(w[a],sc(w[i],c));w[b]=add(w[b],sc(w[i],d))
 assert add(*(mul(a,b) for a,b in zip(inp,w)))==ps[-1]
 rev+=1
# 1 = x*(y0+y1-2*y0*y1)+(1-x)*(same)+(1-y0-y1+2*y0*y1)
# prefix enforces XOR=1. A formal signed moment solution need not be supplied
# by actual evaluation points. Check all normalized local moment choices.
chi=add(var(0,1),var(0,2),sc(var(0,3),-2))
C=[var(1,0),add(one,sc(var(1,0),-1))]
D=add(one,sc(chi,-1))
assert add(*(mul(chi,c) for c in C),D)==one
n=0
for modulus in [2,3,4,5,8,9]:
 for a,b,c in product(range(modulus),repeat=3):
  mu=[1,a,b,c]
  def L(f):
   r={}
   for (i,j),v in f.items():r[i]= (r.get(i,0)+v*mu[j])%modulus
   return {i:v for i,v in r.items() if v}
  if L(D):continue
  assert L(add(*(mul(chi,x) for x in C)))=={0:1}
  n+=1
print(rev,'reverse DAG controls;',n,'prime-power normalization controls')
