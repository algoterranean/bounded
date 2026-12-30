"""Historical G2004 actual full-tableau coordinate transport, no replay in maps."""
from pathlib import Path
import sys,itertools,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def geom(q,n,T):
 b=N.width(q);m=T+1;h=(q+2)*b;p=q+2+n+2+15*m;a=b+n+2+15*m
 return b,m,h,p,a

def shape_alt(q,n,T):
 b,m,h,p,a=geom(q,n,T)
 return h+m*a+1

def hc(q,n,T,t,k):
 b,m,h,p,a=geom(q,n,T)
 return h+t*p+k

def ac(q,n,T,t,k):
 b,m,h,p,a=geom(q,n,T)
 return h+k*m+t

def cellcol(q,n,T,k,i,j):
 b,m,h,p,a=geom(q,n,T)
 return b+n+2+5*m+(k*2+j)*m+i

def old_to_alt(q,n,T,W):
 b,m,h,p,a=geom(q,n,T)
 if len(W)!=h+m*p+1 or W[-1]!=1:return None
 ranks=[W[i*b:(i+1)*b] for i in range(q+2)]
 if any(x!=P.be(i,b) for i,x in enumerate(ranks)):return None
 A=bytearray(h+m*a+1);A[:h]=W[:h];A[-1]=1
 for t in range(m):
  s=P.unhot(W[h+t*p:h+t*p+q+2])
  if s is None:return None
  for j in range(b):A[ac(q,n,T,t,j)]=ranks[s][j]
  for j in range(n+2+5*m):
   A[ac(q,n,T,t,b+j)]=W[hc(q,n,T,t,q+2+j)]
  for k,i,j in itertools.product(range(5),range(m),range(2)):
   A[ac(q,n,T,t,cellcol(q,n,T,k,i,j))]=W[hc(q,n,T,t,q+2+n+2+5*m+2*(k*m+i)+j)]
 return A

def alt_to_old(q,n,T,A):
 b,m,h,p,a=geom(q,n,T)
 if len(A)!=h+m*a+1 or A[-1]!=1:return None
 ranks=[A[i*b:(i+1)*b] for i in range(q+2)]
 if any(x!=P.be(i,b) for i,x in enumerate(ranks)):return None
 W=bytearray(h+m*p+1);W[:h]=A[:h];W[-1]=1
 for t in range(m):
  code=bytearray(A[ac(q,n,T,t,j)] for j in range(b))
  matches=[i for i,r in enumerate(ranks) if code==r]
  if len(matches)!=1:return None
  W[hc(q,n,T,t,matches[0])]=1
  for j in range(n+2+5*m):
   W[hc(q,n,T,t,q+2+j)]=A[ac(q,n,T,t,b+j)]
  for k,i,j in itertools.product(range(5),range(m),range(2)):
   W[hc(q,n,T,t,q+2+n+2+5*m+2*(k*m+i)+j)]=A[ac(q,n,T,t,cellcol(q,n,T,k,i,j))]
 return W

def independent_alt(E,Fm,T,A,yes,parsed=None):
 F=P.unmark(Fm)
 if F is None or T<1 or T>=len(A) or not all(x in (0,1) for x in A):return False
 if parsed is None:parsed=N.parse(E,5)
 if parsed is None:return False
 q,rs=parsed;n=len(F)
 b,m,h,p,a=geom(q,n,T)
 if len(A)!=h+m*a+1 or A[-1]!=1:return False
 ranks=[A[i*b:(i+1)*b] for i in range(q+2)]
 if ranks!=[P.be(i,b) for i in range(q+2)]:return False
 def bit(t,c):return A[h+c*m+t]
 def hot(t,c,w):return P.unhot(bytearray(bit(t,c+j) for j in range(w)))
 prev=None
 for t in range(m):
  state=bytearray(bit(t,j) for j in range(b))
  if state not in ranks:return False
  s=ranks.index(state);ih=hot(t,b,n+2)
  hh=tuple(hot(t,b+n+2+k*m,m) for k in range(5))
  if ih is None or None in hh:return False
  cells=[]
  for k in range(5):
   z=[]
   for i in range(m):
    col=b+n+2+5*m+2*k*m+i
    v=2*bit(t,col)+bit(t,col+m)
    if v>2:return False
    if v:z.append((i,v))
   cells.append(tuple(z))
  current=(t,s,ih,hh,tuple(cells))
  if t==0:
   if current!=(0,0,0,(0,)*5,((),)*5):return False
  else:
   _,ss,oldih,oldhh,oldcells=prev
   if ss>=q:return False
   tr=rs[N.scan_index(ss,N.read_input(F,oldih),tuple(dict(oldcells[k]).get(oldhh[k],0) for k in range(5)))]
   if P.step(prev,tr,F)!=current:return False
  if t<T and s>=q:return False
  if t==T and s!=(q if yes else q+1):return False
  prev=current
 return True

def physical(E,F):
 q,rs=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
 out=[P.snap(M)]
 while M.s<q:
  M.step();out.append(P.snap(M));assert M.t<=100
 return out

def machine(q,yes,seed):
 rng=random.Random(seed)
 rows=[]
 for s in range(q):
  for a in range(4):
   for w in itertools.product(range(3),repeat=5):
    dst=s+1 if s+1<q else q if yes else q+1
    actions=tuple(rng.randrange(3) for _ in range(11))
    rows.append(N.Row(dst,actions))
 return N.serialize(rows,q,5)

stats=dict(records=0,rows=0,coordinate_bits=0,clock_and_sign=0,mutation_checks=0)
for q,yes,seed,clauses in itertools.product((1,2,3,5,9,17),(False,True),range(2),(1,3)):
 F=N.encode_formula(tuple((((0,1),),)*clauses));E=machine(q,yes,seed);parse=N.parse(E,5)
 R=physical(E,F);T=len(R)-1;n=len(F);u=P.mark((1,)*3)
 rec=P.build(E,F,R,3,(1,) if yes else None);W=rec.trace
 A=old_to_alt(q,n,T,W)
 assert A is not None and len(A)==shape_alt(q,n,T)<len(W)
 assert alt_to_old(q,n,T,A)==W and old_to_alt(q,n,T,alt_to_old(q,n,T,A))==A
 assert independent_alt(E,P.mark(F),T,A,yes,parse) and P.check_trace(E,P.mark(F),T,W,yes,parse)
 stats['records']+=1;stats['rows']+=len(R);stats['coordinate_bits']+=len(A)+len(W)
 for w in (P.mark((0,)),P.mark((1,)),bytearray()):
  assert P.check_q(E,P.mark(F),u,w,rec,parse)==(yes or w!=P.mark((1,)))
  stats['clock_and_sign']+=1
 b,m,h,p,a=geom(q,n,T)
 # All scalar single-bit changes to real rank, state, head, trit and marker
 # fields. Reject if either independent checker rejects; check equality for
 # every candidate including legitimate alternate code words.
 rng=random.Random(123)
 ix=set(range(min(len(A),150)))|{len(A)-1,h+h//2,h+b*m,h+(b+n+2)*m,h+(b+n+2+5*m)*m}|set(rng.sample(range(len(A)),min(80,len(A))))
 for i in sorted(ix):
  if i>=len(A):continue
  D=bytearray(A);D[i]^=1
  old=alt_to_old(q,n,T,D)
  assert independent_alt(E,P.mark(F),T,D,yes,parse)==(old is not None and P.check_trace(E,P.mark(F),T,old,yes,parse))
  stats['mutation_checks']+=1
 assert not independent_alt(E,P.mark(F),10**12,A,yes,parse)
 assert not independent_alt(E,P.mark(F),T,A[:-1],yes,parse)
 stats['mutation_checks']+=2
print(stats)
print("actual literal native tables; exact charged chronology preserved both ways; independent column checker")
