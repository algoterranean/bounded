from pathlib import Path
from itertools import product
from math import prod
import sys
root=Path(__file__).resolve().parents[2]
src=root/'C2241_C2248/R2241/check.py'
env={'__file__':str(src)}
exec(src.read_text().split('stats=dict(lattices=0')[0],env)
spaces,dim,rank_mod,N,Circuit,bits=map(env.get,('spaces','dim','rank_mod','N','Circuit','bits'))
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
P=Q.P
def mark(x):return bytes(Q.mark(x))
def affine(p,j):
 pts=list(product(range(p),repeat=j));out=set()
 for S in spaces(p,j):
  for v in pts:
   out.add(frozenset(tuple((a+b)%p for a,b in zip(v,x)) for x in S))
 return sorted(out,key=lambda A:(len(A),tuple(sorted(A))))
def coef(p,d):return prod(1-p**i for i in range(1,d+1))
def order(p,l):
 a=p%l;e=1;v=a
 while v!=1:v=(v*a)%l;e+=1
 return e
cells=precision=rankchecks=lattices=0
for p,j in [(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1),(5,2)]:
 A=affine(p,j);n=len(A);ds=[dim(S,p) for S in A];mu=[coef(p,d) for d in ds]
 Z=[[int(B<=S) for B in A] for S in A];ss=[{k for k,v in enumerate(row) if v} for row in Z]
 assert all(row[i] and not any(row[i+1:]) for i,row in enumerate(Z))
 M=[[int(bool(S&T)) for T in A] for S in A]
 other=3 if p==2 else 2
 primes=(p,other)
 for i in range(n):
  for k in range(n):
   I=ss[i]&ss[k];assert sum(mu[a] for a in I)==M[i][k];cells+=1
   for l in primes:
    for s in (1,2,3):
     mod=l**s;assert sum(mu[a] for a in I if mu[a]%mod)%mod==M[i][k];precision+=1
 R=[row.copy() for row in M]
 for i in range(n):
  for a in range(i):
   if Z[i][a]:R[i]=[x-y for x,y in zip(R[i],R[a])]
 for i in range(n):
  for a in range(i):
   if Z[i][a]:
    for k in range(n):R[k][i]-=R[k][a]
 assert R==[[mu[i] if i==k else 0 for k in range(n)] for i in range(n)]
 e=order(p,other)
 assert rank_mod(M,p)==n
 assert rank_mod(M,other)==sum(d<e for d in ds);rankchecks+=2;lattices+=1
 print('affine intersection p,j,all,other,order,other widths',p,j,n,other,e,[sum(a%other**s!=0 for a in mu) for s in (1,2,3)])
print('exact affine lattice diagnostics',lattices,'integer cells',cells,'precision cells',precision,'field rank checks',rankchecks)
# Actual row F_A is an affine-flat membership CNF with uniquely forced
# XOR gates. Column B supplies public affine restriction on its first j
# raw witness bits. A genuine Q assignment must satisfy F_A; only this
# external comparison is restricted, not the original physical fields.
def asint(v):return sum(a<<i for i,a in enumerate(v))
def parity(a):return a.bit_count()&1
def equations(S,j):
 V=list(map(asint,S));eq=[]
 for a in range(1,1<<j):
  z={parity(a&v) for v in V}
  if len(z)==1:eq.append((a,next(iter(z))))
 return eq
def build(j,eq):
 c=Circuit(j)
 for a,b in eq:
  ix=[i for i in range(j) if a>>i&1]
  if not ix:
   t=c.gate((),lambda:0)
  else:
   t=ix[0]
   for k in ix[1:]:t=c.gate((t,k),lambda x,y:x^y)
  c.C.append(((t,b),))
 return c
def solve(j,eq):
 B={}
 for a,b in eq:
  while a:
   k=a.bit_length()-1
   if k not in B:B[k]=(a,b);break
   x,y=B[k];a^=x;b^=y
  else:
   if b:return None
 x=0
 for k,(a,b) in sorted(B.items()):
  x|=(b^parity(a&x))<<k
 return x
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);u=Q.mark((1,))
rawchecks=qchecks=packetbits=pairs=repairs=0
for j in (1,2,3):
 A=affine(2,j)
 for i,S in enumerate(A):
  eq=equations(S,j);c=build(j,eq);raw=c.raw()
  for x in product((0,1),repeat=j):
   w=c.assignment(x)
   assert bool(Q.val(mark(raw),mark(w)))==(x in S);rawchecks+=1
  chosen=False
  for T in A:
   p=solve(j,eq+equations(T,j));assert (p is not None)==bool(S&T);pairs+=1
   if p is None:continue
   w=c.assignment(bits(j,p));assert Q.val(mark(raw),mark(w))
   assert bits(j,p) in T;repairs+=1
   if not chosen and j<=2:
    M=N.Machine(raw,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
    h=[P.snap(M)];M.step();h.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,raw,h,1,w)))
    assert Q.qcheck(E,u,Q.mark(raw),b'',z,ep)
    qchecks+=1;packetbits+=len(z);chosen=True
print('actual affine row raw checks',rawchecks,'public affine column pairs',pairs,'genuine syndrome repairs',repairs,'actual full Q',qchecks,'packed bits',packetbits)
