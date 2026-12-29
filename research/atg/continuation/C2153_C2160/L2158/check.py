"""Canonical conservative extension elimination, actual marked witness maps/Q."""
from pathlib import Path
import sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'
sys.path.insert(0,str(p))
import outer as Q
N=Q.N;P=Q.P
# Raw parser from prior historical literal interface.
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1505_C1512/A1510'))
import closure2sat as raw
rng=random.Random(2158)
stats=dict(formulas=0,assignment_projects=0,canonical_assignments=0,actual_lifts=0,
           eliminated_vertices=0,nonfunctional_vertices=0,pure_vertices=0,idempotence=0,
           shell_cases=0,shell_gates=0,raw_bits=0,key_bits=0,
           genuine_Q1=0,genuine_Q2=0,physical_steps=0,packed_bits=0)
def clause(c):
 C=frozenset(c)
 if any((j,1-b) in C for j,b in C):return None
 return C
def antichain(C):
 D={x for c in C if (x:=clause(c)) is not None}
 return {x for x in D if not any(y<x for y in D)}
def satisfies(C,w):return all(any(w[j]==b for j,b in c) for c in C)
def normalize(F,k=2,count=True):
 C0=raw.parse(F);assert C0 is not None
 width=raw.width(C0);C=antichain(C0);rec=[]
 while True:
  vars={j for c in C for j,b in c}
  if not vars:break
  v=max(vars);local={c for c in C if any(j==v for j,b in c)}
  pol={b for c in local for j,b in c if j==v}
  earlier=sorted({j for c in local for j,b in c if j!=v})
  assert all(j<v for j in earlier)
  if len(pol)==1:
   rule=('pure',next(iter(pol)));stats['pure_vertices']+=int(count)
  else:
   if len(earlier)>k:break
   values={};nonfun=False
   for a in itertools.product((0,1),repeat=len(earlier)):
    w=dict(zip(earlier,a));B=[]
    for b in (0,1):
     w[v]=b
     if satisfies(local,w):B.append(b)
    if not B:break
    values[a]=B[0];nonfun|=len(B)==2
   if len(values)!=(1<<len(earlier)):break
   rule=('table',values);stats['nonfunctional_vertices']+=int(count)*nonfun
  rec.append((v,earlier,rule));C-=local;stats['eliminated_vertices']+=int(count)
 names=sorted({j for c in C for j,b in c});ix={j:i for i,j in enumerate(names)}
 G=tuple(sorted(tuple(sorted((ix[j],b) for j,b in c)) for c in C))
 K=raw.encode(G)
 assert len(K)<=len(F)
 return K,(width,names,rec)
def project(F,K,meta,w):
 width,names,rec=meta;a=raw.unmark(w)
 if a is None or len(a)!=width:return ()
 return raw.mark(tuple(a[j] for j in names))
def lift(F,K,meta,a):
 width,names,rec=meta;w=[0]*width;u=raw.unmark(a)
 assert u is not None and len(u)==len(names) and raw.verify(K,a)
 for j,v in zip(names,u):w[j]=v
 for j,earlier,rule in reversed(rec):
  w[j]=rule[1] if rule[0]=='pure' else rule[1][tuple(w[x] for x in earlier)]
 out=raw.mark(w);assert raw.verify(F,out);return out
def validate(F):
 K,meta=normalize(F);K2,_=normalize(K,count=False);assert K2==K;stats['idempotence']+=1
 n=raw.width(raw.parse(F));m=raw.width(raw.parse(K));orig=False;reduced=False
 for x in itertools.product((0,1),repeat=n):
  a=raw.mark(x)
  if raw.verify(F,a):
   orig=True;b=project(F,K,meta,a);assert raw.verify(K,b);stats['assignment_projects']+=1
 for y in itertools.product((0,1),repeat=m):
  b=raw.mark(y);stats['canonical_assignments']+=1
  if raw.verify(K,b):
   reduced=True;w=lift(F,K,meta,b);assert raw.verify(F,w);stats['actual_lifts']+=1
 assert orig==reduced
 stats['formulas']+=1
for n in range(0,8):
 for _ in range(60):
  C=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(5))) if n else () for _ in range(rng.randrange(12)))
  validate(raw.encode(C))
# Mixed-polarity total but nonfunctional output v=2, earlier a=0,b=1.
F=raw.encode((((0,1),(2,1)),((0,0),(1,1),(2,0))))
K,mt=normalize(F);assert raw.parse(K)==() and mt[2];validate(F)
# Mixed non-total: v=2 local clauses can simultaneously require both
# v=1 and v=0 at a=b=0; must not eliminate that greatest variable.
F=raw.encode((((0,1),(2,1)),((1,1),(2,0))))
K,mt=normalize(F);assert not mt[2];validate(F)
# Gate constraints using truth-table forbidden tuples, actual raw labels.
def gate(v,inputs,f):
 C=[]
 for a in itertools.product((0,1),repeat=len(inputs)):
  for b in (0,1):
   if b!=f(*a):C.append(tuple((j,1-x) for j,x in zip(inputs,a))+((v,1-b),))
 return C
# Conservative arbitrary local relation (nonfunctional when a=b=1).
def nd(v,a,b):return [((a,1),(v,1)),((a,0),(b,1),(v,0))]
def shell(base,stream):
 M=[tuple(c) for c in base]
 names=sorted({j for c in M for j,b in c}) or [0]
 # arbitrary optional supersets, including fresh labels but no shell vars
 for i,v in enumerate(stream[:6]):
  if base:M.append(tuple(base[i%len(base)])+((max(names)+i+1,v),))
 used=sorted({j for c in M for j,b in c}) or [0,1]
 if len(used)<2:used.append(max(used)+1)
 start=max(used)+1
 for i in range(min(len(stream),24)):
  a=used[(i+stream[i])%len(used)];b=used[(i*3+1+stream[i])%len(used)]
  if a==b:b=used[(used.index(a)+1)%len(used)]
  v=start+i
  g=(i+stream[i])%5
  if g==0:M.extend(gate(v,[a,b],lambda x,y:x&y))
  if g==1:M.extend(gate(v,[a,b],lambda x,y:x^y))
  if g==2:M.extend(gate(v,[a,b],lambda x,y:x|y))
  if g==3:M.extend(gate(v,[a],lambda x:1-x))
  if g==4:M.extend(nd(v,a,b))
  used.append(v);stats['shell_gates']+=1
 return tuple(M)
# Genuine actual native Q1 history determines arbitrary shell choices.
def machine(q,yes):
 rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(s%3,1,2,0,1,2,2,0,1,2,1))
       for s in range(q) for a in range(4) for W in itertools.product(range(3),repeat=5)]
 return N.serialize(rows,q,5)
def genuine(E,Fm,a,challenge,yes):
 F=Q.unmark(Fm);q,rows=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:M.step();R.append(P.snap(M))
 rec=P.build(E,F,R,4,Q.unmark(a) if yes else None);U=Q.mark((1,)*4);z=Q.packet(rec)
 assert Q.qcheck(E,U,Fm,challenge,z)
 stats['physical_steps']+=rec.t;stats['packed_bits']+=len(z)
 return U,z
# Core max variable 2 has a NON-total mixed-polarity relation. It survivor
# ensures canonical key nontrivial after all optional shell gates stripped.
CORE=(((0,1),(2,1)),((1,1),(2,0)))
KF=raw.encode(CORE);K0,m0=normalize(KF);assert not m0[2] and K0==KF
a0=raw.mark((1,1,0));assert raw.verify(K0,a0)
for yes in (False,True):
 for q in (2,3,5,7):
  E=machine(q,yes);F1=raw.encode((((0,1),),));U,z=genuine(E,F1,raw.mark((1,)),bytearray(),yes)
  stats['genuine_Q1']+=1
  # Actual history-derived bit stream: select evenly spaced bits of packed trace.
  trace=Q.decode(E,F1,U,z).trace
  stream=[trace[(i*17+q)%len(trace)] for i in range(16+q)]
  F=raw.encode(shell(CORE,stream));K,meta=normalize(F)
  assert K==K0
  w=lift(F,K,meta,a0);assert raw.verify(F,w)
  compact_c=raw.mark((0,0,0)) # invalid for core; lift not defined on NO challenge
  c_raw=raw.mark((0,)*meta[0])
  assert project(F,K,meta,c_raw)==compact_c and not raw.verify(K,compact_c) and not raw.verify(F,c_raw)
  U2,z2=genuine(E,F,w,c_raw,yes);stats['genuine_Q2']+=1
  stats['shell_cases']+=1;stats['raw_bits']+=len(F);stats['key_bits']+=len(K)
print(stats)
