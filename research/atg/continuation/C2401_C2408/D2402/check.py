"""Actual fixed two-tape .search prefix representation and MFV heap control.
Parity example is a codec smoke test, NOT a witness for P != uniform NC1.
"""
from pathlib import Path
import sys,itertools,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
q=2
def source():
 rows=[]
 for s,a,w in itertools.product(range(2),range(4),itertools.product(range(3),repeat=2)):
  dest=(q if s else q+1) if a==3 else s^(a==2)
  rows.append(N.Row(dest,(w[0],w[1],2 if a!=3 else 1,1,1,0)))
 return N.serialize(rows,q,2)
E=source();pq,rs=N.parse(E,2);assert pq==q
b=N.width(q)

def row_of(M):
 return (M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in t.items() if x)) for t in M.tapes),tuple(M.out))

def step(row,F):
 s,ih,H,C,O=row
 if s>=q:return row
 r=rs[N.scan_index(s,N.read_input(F,ih),tuple(dict(C[k]).get(H[k],0) for k in range(2)))];a=r.actions
 nh=min(len(F)+1,max(0,ih+a[2]-1))
 HH=tuple(max(0,H[j]+a[3+j]-1) for j in range(2))
 CC=[]
 for k in range(2):
  D=dict(C[k]);D[H[k]]=a[k];CC.append(tuple(sorted((i,x) for i,x in D.items() if x)))
 OO=O+((int(a[5]==2),) if a[5] else ())
 return r.dest,nh,HH,tuple(CC),OO

def width(n,t):return (q+2)*b+(t+1)*(q+2+n+2+8*(t+1))+1

def pack(F,R):
 t=len(R)-1;m=t+1
 W=bytearray()
 for i in range(q+2):W.extend(P.be(i,b))
 for s,ih,H,C,O in R:
  W.extend(P.hot(q+2,s));W.extend(P.hot(len(F)+2,ih))
  for h in H:W.extend(P.hot(m,h))
  for tape in C:
   D=dict(tape)
   for i in range(m):W.extend(P.be(D.get(i,0),2))
  W.extend(P.hot(m,len(O)));W.extend(O);W.extend([0]*(m-len(O)))
 W.append(1);assert len(W)==width(len(F),t)
 return W

def decode(F,t,W):
 m=t+1
 if len(W)!=width(len(F),t) or W[-1]!=1 or any(x not in (0,1) for x in W):return None
 i=0
 def take(k):
  nonlocal i
  v=W[i:i+k];i+=k;return v
 for j in range(q+2):
  if take(b)!=P.be(j,b):return None
 R=[]
 for r in range(m):
  s=P.unhot(take(q+2));ih=P.unhot(take(len(F)+2));H=tuple(P.unhot(take(m)) for _ in range(2))
  if s is None or ih is None or None in H:return None
  C=[]
  for _ in range(2):
   cells=[]
   for j in range(m):
    z=P.val(take(2))
    if z==3:return None
    if z:cells.append((j,z))
   C.append(tuple(cells))
  d=P.unhot(take(m));O=take(m)
  if d is None or any(O[d:]):return None
  row=(s,ih,H,tuple(C),tuple(O[:d]));R.append(row)
 if R[0]!=(0,0,(0,0),((),()),()):return None
 if any(step(R[i],F)!=R[i+1] for i in range(t)):return None
 return R

def extend(F,t,W):
 # Supplied-history map; only one further physical transition, or freeze.
 R=decode(F,t,W)
 if R is None:return None
 return pack(F,R+[step(R[-1],F)])

def mfv_word(a,G,I):
 return P.mark(bytearray([1]*a+[0])+bytearray(G)+bytearray(I))

def all_nodes(a,G,I):
 Y=[0]*(2*a)
 for j in range(a):Y[a+j]=I[j]
 for v in range(a-1,0,-1):Y[v]=(Y[2*v]&Y[2*v+1]) if G[v] else (Y[2*v]|Y[2*v+1])
 return Y

def old_heap_verify(F,Y):
 raw=P.unmark(F)
 if raw is None:return False
 try:a=raw.index(0)
 except ValueError:return False
 if a<1 or len(raw)!=3*a+1 or len(Y)>2*a:return False
 y=lambda j:Y[j] if j<len(Y) else 0
 return all(y(a+j)==raw[2*a+1+j] for j in range(a)) and all(y(v)==((y(2*v)&y(2*v+1)) if raw[a+1+v] else (y(2*v)|y(2*v+1))) for v in range(1,a))

stats=dict(inputs=0,prefixes=0,frozen_extensions=0,actual_rows=0,rejected_mutations=0,heap_arrays=0,heap_bits=0)
fixture=Path('/tmp/D2402-fixture');fixture.mkdir(exist_ok=True)
(fixture/'E').write_bytes(bytearray(E))
for n in range(6):
 for F in itertools.product(range(2),repeat=n):
  T=n+4;M=N.Machine(F,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
  R=[row_of(M)]
  while M.s<q:
   M.step();R.append(row_of(M))
  assert M.t<=T and (M.s==q)==bool(sum(F)%2)
  first=M.t;R.extend([R[-1]]*(T-first))
  for t in range(T+1):
   W=pack(F,R[:t+1]);assert decode(F,t,W)==R[:t+1]
   if t<T:assert extend(F,t,W)==pack(F,R[:t+2])
   if t>=first and t<T:stats['frozen_extensions']+=1
   bad=bytearray(W);bad[(q+2)*b]^=1;assert decode(F,t,bad) is None
   stats['rejected_mutations']+=1;stats['prefixes']+=1;stats['actual_rows']+=t+1
   if F==(1,0,1):
    (fixture/'F').write_bytes(P.mark(F))
    (fixture/f'W{t}').write_bytes(W)
  stats['inputs']+=1
rng=random.Random(2402)
for a in range(1,32):
 for _ in range(8):
  G=[rng.randrange(2) for j in range(a)];I=[rng.randrange(2) for j in range(a)]
  W=mfv_word(a,G,I);Y=all_nodes(a,G,I)
  assert old_heap_verify(W,Y)
  for v in range(1,2*a):
   bad=Y[:];bad[v]^=1;assert not old_heap_verify(W,bad);stats['rejected_mutations']+=1
  stats['heap_arrays']+=1;stats['heap_bits']+=2*a-1
print(stats)
