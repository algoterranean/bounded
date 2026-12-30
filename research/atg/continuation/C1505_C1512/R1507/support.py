"""Canonical actual marked raw CNF support compiler. Reuses pinned E1502 parser/verifier, not host SAT."""
from itertools import combinations, product
from pathlib import Path
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,unmark,TAG0,TAG1,DELIM,tag
MAGIC=(1,1,0,0,1,0)

def make(X,C,k):
 m=len(X); assert 0<=k<=m and all(j<m for clause in C for j,b in clause)
 cword=encode(C)
 meta=(*MAGIC,*([1]*k),0,*cword)
 body=[tag(x) for x in meta]+[DELIM]
 sel=list(range(1,m+1));off=m+1;bases=[];gates=[]
 for j,F in enumerate(X):
  f=parse(F);assert f is not None
  n=width(f);bases.append((off,n))
  for clause in f:body.append(((sel[j],0),)+tuple((off+i,b) for i,b in clause))
  off+=n
 for clause in C:body.append(tuple((sel[j],b) for j,b in clause))
 # threshold DP: p[i,r] = p[i-1,r] OR (z_i AND p[i-1,r-1])
 c0,c1=off,off+1;off+=2;body += [((c0,0),),((c1,1),)]
 def andgate(a,b):
  nonlocal off
  g=off;off+=1;gates.append((g,a,b,0));body.extend([((a,0),(b,0),(g,1)),((a,1),(g,0)),((b,1),(g,0))]);return g
 def orgate(a,b):
  nonlocal off
  g=off;off+=1;gates.append((g,a,b,1));body.extend([((a,1),(b,1),(g,0)),((a,0),(g,1)),((b,0),(g,1))]);return g
 if k<m:
  row=[c1]+[c0]*(k+1)
  for z in sel:
   row=[c1]+[orgate(row[r],andgate(z,row[r-1])) for r in range(1,k+2)]
  body.append(((row[k+1],0),))
 body.append(((off-1,1),(off-1,0)))
 # disjoint from base keys, by exact literal length.
 body.extend([TAG0]*(1+max(map(len,X),default=0)))
 return encode(tuple(body)),(sel,bases,gates,c0,c1,off)

def decode(X,F):
 cs=parse(F)
 if cs is None:return None
 bits=[]
 for c in cs:
  if c==DELIM:break
  if c==TAG0:bits.append(0)
  elif c==TAG1:bits.append(1)
  else:return None
 else:return None
 if tuple(bits[:len(MAGIC)])!=MAGIC:return None
 h=bits[len(MAGIC):]
 if 0 not in h:return None
 k=h.index(0);C=parse(tuple(h[k+1:]));m=len(X)
 if C is None or k>m or any(j>=m for clause in C for j,b in clause):return None
 G,L=make(X,C,k)
 return (C,k,L) if G==tuple(F) else None

def evalC(C,z):return all(any(z[j]==b for j,b in clause) for clause in C)
def solve(C,m,k):
 for r in range(min(k,m-1)+1):
  for S in combinations(range(1,m),r):
   z=tuple(int(j in S) for j in range(m))
   if evalC(C,z):return z
 return None

def lift(X,L,z,bank):
 sel,bases,gates,c0,c1,n=L;a=[0]*n;a[c1]=1
 for j,b in enumerate(z):
  a[sel[j]]=b
  if b:
   assert verify(X[j],bank[j]);off,s=bases[j];a[off:off+s]=unmark(bank[j])
 for g,x,y,op in gates:a[g]=(a[x]|a[y]) if op else (a[x]&a[y])
 return mark(a)

def project(L,w):
 sel,bases,*_=L;a=unmark(w);assert a is not None
 return tuple(a[j] for j in sel),{j:mark(a[o:o+n]) for j,(o,n) in enumerate(bases) if a[sel[j]]}

if __name__=='__main__':
 rng=random.Random(1507);solves=lifts=projections=neg=decode_bad=0
 for m in range(1,6):
  X=[encode(tuple([((0,1),)]*(j+1))) for j in range(m)];bank={j:mark((1,)) for j in range(m)}
  for _ in range(25):
   C=tuple(tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(5)))
   for k in range(m+1):
    F,L=make(X,C,k);assert decode(X,F)==(C,k,L)
    assert decode(X,F[:-3]+(0,)+F[-3:]) is None;decode_bad+=1
    z=solve(C,m,k);ref=[b for b in product(range(2),repeat=m) if b[0]==0 and sum(b)<=k and evalC(C,b)]
    assert (z is not None)==bool(ref);solves+=1
    if z is not None:
     w=lift(X,L,z,bank);assert verify(F,w);lifts+=1
    for b in product(range(2),repeat=m):
     if sum(b)<=k and evalC(C,b):
      w=lift(X,L,b,bank);assert verify(F,w)
      c,ws=project(L,w);assert c==b and all(verify(X[j],v) for j,v in ws.items());projections+=1
      if z is None:assert c[0] and 0 in ws;neg+=1
 print('solves',solves,'actual marked lifts',lifts,'actual raw projections',projections,'NO-anchor projections',neg,'bad decodes',decode_bad)
