from pathlib import Path
from itertools import product
import random
root=Path(__file__).resolve().parents[2]
src=root/'C2209_C2216/ROOT2215/check.py'
env={'__file__':str(src)}
exec(src.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser,bits=map(env.get,('Q','N','parser','bits'))
P=Q.P
def mark(x):return bytes(Q.mark(x))
def par(a):return a.bit_count()%2
def rank(forms):
 B={}
 for a in forms:
  while a:
   j=a.bit_length()-1
   if j not in B:B[j]=a;break
   a^=B[j]
 return len(B)
def valuation(w,m):return bits(m,w)
rng=random.Random(2238)
checks=fibers=nonempty=rawchecks=0
for m in range(1,5):
 clauses=[tuple(((i,0),(i,1))) for i in range(m)]
 # Taut markers pay exact raw width but impose no witness constraints.
 for j in range(18):
  core=tuple(tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5)))
  F=mark(N.encode_formula(core+tuple(clauses)))
  nontriv=[c for c in core if not any((i,1-b) in c for i,b in c)]
  allw=list(range(1<<m))
  for w in allw:
   direct=all(any((w>>i&1)==b for i,b in c) for c in core)
   assert bool(Q.val(F,mark(valuation(w,m))))==direct;rawchecks+=1
  # Shared affine column charts, row-dependent optional XOR reconstruction.
  # Each chart fixed across generated formula rows for each m.
  for basis in [tuple(1<<i for i in range(m)),tuple(1<<i for i in range(max(0,m-1))),tuple((1<<i)^1 for i in range(1,m))]:
   t=len(basis);shift=0
   # Fixed decoder uses row's first literal sign to optionally flip bit0.
   delta=core[0][0][1]
   ws=[delta^shift for z in range(1<<t)]
   for z in range(1<<t):
    for i,b in enumerate(basis):
     if z>>i&1:ws[z]^=b
   assert len(set(ws))==len(ws)
   for sel in product(*nontriv):
    L=[sum(((b>>i)&1)<<k for k,b in enumerate(basis)) for i,s in sel]
    bvec=[s^((delta^shift)>>i&1) for i,s in sel]
    H=[z for z in range(1<<t) if all(par(a&z)==b for a,b in zip(L,bvec))]
    r=rank(L);fibers+=1
    if H:
     nonempty+=1;assert len(H)==1<<(t-r)
     for z in H:
      assert Q.val(F,mark(valuation(ws[z],m)));checks+=1
print('actual raw row-dependent affine selector fibers',fibers,'nonempty',nonempty,'literal Val checks',checks,'all raw truth checks',rawchecks)
# Actual universal x=3 parser and true physical immediate-YES packets.
T,m=5,1
c,A,v,out=parser(T,m)
A=tuple(A)+N.encode_formula(tuple(((j,0),(j,1)) for j in range(c.n+len(c.g))))
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);u=Q.mark((1,))
M=N.Machine(A,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
h=[P.snap(M)];M.step();h.append(P.snap(M))
packets=packetbits=0
for b in (0,1):
 F=tuple(N.encode_formula((((0,b),),)))
 for w in ((0,),(1,)):
  a=c.assignment(F+w+bits(3,3)+bits(3,0))
  assert bool(N.raw_verify(A,a))==bool(w==(b,))
  if w!=(b,):continue
  z=bytes(Q.packet(P.build(E,A,h,1,a)))
  assert Q.qcheck(E,u,Q.mark(A),b'',z,ep)
  packets+=1;packetbits+=len(z)
print('actual x3 positive parser packets',packets,'packed bits',packetbits)
