"""Actual historical packed-Q compound scan, graph may/must, subsumption keys."""
from pathlib import Path
import sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'
sys.path.insert(0,str(p))
import outer as Q
N=Q.N;P=Q.P;rng=random.Random(2150)
stats=dict(graph_rows=0,product_edges=0,may_labels=0,must_labels=0,
           graph_path_controls=0,actual_Q1=0,actual_Q2=0,physical_steps=0,
           raw_clauses=0,optional_supersets=0,raw_bits=0,canonical_bits=0,
           projected_challenges=0,yes_lifts=0,no_lifts=0,distinct_literal_pairs=0)
scans=list(itertools.product(range(4),range(3),range(3),range(3),range(3),range(3)))
def clause(c):
 C=frozenset(c)
 if any((j,1-b) in C for j,b in C):return None
 return C
def reduced(C):
 D={c for x in C if (c:=clause(x)) is not None}
 return {x for x in D if not any(y<x for y in D)}
def key(C):
 D=reduced(C);names=sorted({j for c in D for j,b in c});idx={j:i for i,j in enumerate(names)}
 G=tuple(sorted(tuple(sorted((idx[j],b) for j,b in c)) for c in D))
 return Q.mark(N.encode_formula(G)),names
def lift(a,n,names):
 v=Q.unmark(a);assert v is not None and len(v)==len(names)
 w=[0]*n
 for i,j in enumerate(names):w[j]=v[i]
 return Q.mark(w)
def project(w,n,names):
 x=Q.unmark(w)
 if x is None or len(x)!=n:return bytearray()
 return Q.mark(tuple(x[j] for j in names))
def reachable(edges,start,skip=None):
 adj={}
 for u,v,C in edges:
  if skip is None or skip not in C:adj.setdefault(u,[]).append(v)
 seen={start};q=[start]
 for u in q:
  for v in adj.get(u,[]):
   if v not in seen:seen.add(v);q.append(v)
 return seen
def maymust(edges,start,sink):
 F=reachable(edges,start);R=reachable([(v,u,C) for u,v,C in edges],sink)
 assert sink in F;live=[(u,v,C) for u,v,C in edges if u in F and v in R]
 may=set().union(*(C for u,v,C in live))
 must={c for c in may if sink not in reachable(live,start,c)}
 return may,must
# Independent acyclic graph brute comparisons with random finite labels.
for _ in range(240):
 n=rng.randrange(2,8);E=[]
 for i in range(n-1):
  for j in range(i+1,n):
   if j==i+1 or rng.randrange(2):
    E.append((i,j,set(v for v in range(6) if rng.randrange(3)==0)))
 def paths(s,hit):
  if s==n-1:yield hit;return
  for u,v,C in E:
   if u==s:yield from paths(v,hit|C)
 pathsets=list(paths(0,set()));may,must=maymust(E,0,n-1)
 assert may==set.union(*pathsets) and must==set.intersection(*pathsets)
 stats['graph_path_controls']+=len(pathsets)
# A concrete compound source uses full genuine trace, prefix state parity
# (cocycle) and an additional finite parity automaton over scanned symbols.
M0=frozenset(((0,1),));M1=frozenset(((2,0),(4,1)));CORE={M0,M1}
def machine(yes):
 q=8;rows=[]
 for s in range(q):
  for a,*w in scans:
   v=s+1 if s<4 else 5+(a&1) if s==4 else 7 if s in (5,6) else q if yes else q+1
   rows.append(N.Row(v,(0,0,0,0,0,2 if s<4 else 1,1,1,1,1,1)))
 return N.serialize(rows,q,5)
def phi(s):return (s>>1)&1
def emit(s,a,w,rr,acc,flag):
 d=rr.dest;out=[]
 if s==0:out.append(M0)
 if s==7:out.append(M1)
 # Nontrivial optional clauses depend on prefix cocycle + scan automaton
 # and on actual local symbols, not just number of duplicate clauses.
 j=5+2*s+acc+3*flag
 out.extend([M0|{(j,a&1)},M1|{(j+1,w[0]&1)}])
 return out
def model(parsed,yes):
 q,rows=parsed;E=[]
 for s in range(q):
  acc=phi(0)^phi(s)
  for flag in (0,1):
   for a,*w in scans:
    rr=rows[N.scan_index(s,a,w)];v=rr.dest
    C=set(emit(s,a,w,rr,acc,flag))
    E.append(((s,flag),(v,flag^(a&1)),C))
 sink=('terminal',int(yes));terminal=q if yes else q+1
 E.extend([((terminal,b),sink,set()) for b in (0,1)])
 stats['product_edges']+=len(E)
 # All edge labels other than core contain mandatory source clause; hence
 # only test mandatory label removal for exact completeness on all paths.
 # Full may/must checked too for this finite actual-control label set.
 may,must=maymust(E,(0,0),sink)
 assert CORE<=must and all(any(d<=c for d in CORE) for c in may)
 assert reduced(may)==reduced(must)==CORE
 stats['may_labels']+=len(may);stats['must_labels']+=len(must)
def genuine(E,Fm,a,challenge,yes):
 F=Q.unmark(Fm);q,rows=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:
  M.step();R.append(P.snap(M));assert len(R)<100
 rec=P.build(E,F,R,4,Q.unmark(a) if yes else None);U=Q.mark((1,)*4);z=Q.packet(rec)
 assert Q.qcheck(E,U,Fm,challenge,z)
 stats['physical_steps']+=rec.t
 return U,z
def raw_scan(E,U,Fm,z):
 # Source reads actual entire historic packed physical trace from Q.
 q,table=N.parse(E,5);rec=Q.decode(E,Fm,U,z);F=Q.unmark(Fm);n=len(F);T=rec.t;W=rec.trace;pos=(q+2)*N.width(q)
 def take(k):
  nonlocal pos
  out=W[pos:pos+k];pos+=k;return out
 prev=None;acc=0;flag=0;C=[]
 for t in range(T+1):
  s=P.unhot(take(q+2));h=P.unhot(take(n+2));H=tuple(P.unhot(take(T+1)) for _ in range(5))
  tapes=[]
  for k in range(5):
   c=[]
   for j in range(T+1):
    v=P.val(take(2))
    if v:c.append((j,v))
   tapes.append(tuple(c))
  row=t,s,h,H,tuple(tapes)
  if prev:
   _,ss,hh,HH,CC=prev;a=N.read_input(F,hh);w=tuple(dict(CC[k]).get(HH[k],0) for k in range(5));rr=table[N.scan_index(ss,a,w)]
   assert P.step(prev,rr,F)==row and acc==phi(0)^phi(ss)
   C.extend(emit(ss,a,w,rr,acc,flag))
   # Extra clause depends on actual prefix elapsed and actual raw length.
   # Potentially enormous new unary label; syntactic superset certificate
   # avoids needing any finite may-label enumeration for these extras.
   C.append(M0|{(n+t+35,flag)})
   acc^=phi(ss)^phi(s);flag^=a&1
  prev=row
 assert pos==len(W)-1
 return tuple(tuple(sorted(c)) for c in C),acc
forms=[((),()),((((0,1),),),(1,)),((((1,0),),),(0,0)),((((0,0),(2,1)),),(0,0,0))]
expected_key,expected_names=key(CORE)
assert expected_names==[0,2,4]
expected_a=Q.mark((1,0,0))
assert Q.val(expected_key,expected_a)
for yes in (False,True):
 E=machine(yes);parsed=N.parse(E,5);stats['graph_rows']+=len(parsed[1]);model(parsed,yes)
 actual_outputs=[]
 for C,v in forms:
  F=Q.mark(N.encode_formula(C));U,z=genuine(E,F,Q.mark(v),bytearray(),yes);stats['actual_Q1']+=1
  emitted,acc=raw_scan(E,U,F,z);Fm=Q.mark(N.encode_formula(emitted));K,names=key(emitted)
  assert K==expected_key and names==expected_names
  actual_outputs.append(bytes(Fm));stats['raw_clauses']+=len(emitted)
  stats['optional_supersets']+=sum(frozenset(c) not in CORE for c in emitted)
  stats['raw_bits']+=len(Fm);stats['canonical_bits']+=len(K)
  width=1+max(j for c in emitted for j,b in c);w=lift(expected_a,width,names)
  assert Q.val(Fm,w) and project(w,width,names)==expected_a
  # Source's compact challenge uses endpoint/cocycle-derived x0 bit,
  # with deliberately invalid core when real old sign is NO.
  compact_c=Q.mark((int(yes),acc,1))
  raw_c=lift(compact_c,width,names)
  assert project(raw_c,width,names)==compact_c
  assert not Q.val(Fm,raw_c) or Q.val(K,compact_c)
  if not yes:assert not Q.val(K,compact_c) and not Q.val(Fm,raw_c)
  stats['projected_challenges']+=1
  U2,z2=genuine(E,Fm,w,raw_c,yes);stats['actual_Q2']+=1
  if yes:stats['yes_lifts']+=1
  else:stats['no_lifts']+=1
 stats['distinct_literal_pairs']+=sum(a!=b for a,b in itertools.combinations(actual_outputs,2))
print(stats)
