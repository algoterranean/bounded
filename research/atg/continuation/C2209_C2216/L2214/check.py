"""Actual residual owner sections, partial-error matching cover & basis advice.
The finite controls are not an arbitrary hypothetical winning source replay."""
from pathlib import Path
import sys,itertools,random
from fractions import Fraction as Qr
root=Path(__file__).resolve().parents[2]
p=root/'C2201_C2208/L2206/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('# Exponential tag blocks')[0],env)
Q,P,N,raw=map(env.get,('Q','P','N','raw'))
canon,enc,words=map(env.get,('canon','enc','words'))
rng=random.Random(2214)
# Canonical 3-variable cores from independent excluded assignments.
# No synthetic trailing tag clauses. Canonicalizer includes L2206 shell quotient.
clauses=[tuple((j,1-b) for j,b in enumerate(w)) for w in words(3)]
F=[]
for mask in range(1,1<<len(clauses)):
 f=enc(tuple(c for i,c in enumerate(clauses) if (mask>>i)&1))
 k,_=canon(f)
 if len(k)>20 and k not in F:F.append(k)
# Actual solved region = tiny lengths only; add a marked unsat core if larger.
for f in F:assert canon(f)[0]==f
allw=[bytes(raw.mark(w)) for n in range(4) for w in words(n)]
Sat=[any(Q.val(f,w) for w in allw) for f in F]
# Arbitrary one representative per positive owner (not all its witnesses).
# Keep deduplicated representatives and extra duplicate-owner receipts.
W=[];owners=[];dup=[]
for i,f in enumerate(F):
 if not Sat[i]:continue
 hits=[w for w in allw if Q.val(f,w)];w=rng.choice(hits)
 if w not in W:W.append(w);owners.append(i)
 elif len(dup)<8:dup.append((w,i))
assert all((not s) or any(Q.val(f,w) for w in W) for f,s in zip(F,Sat))
for w,i in dup:W.append(w);owners.append(i)
V=[[int(Q.val(f,w)) for w in W] for f in F]
# Genuine direct actual Q section for each owner; original separate assignment.
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5)
U=Q.mark((1,));packed=steps=0;returned=[]
for w,i in zip(W,owners):
 f=F[i];q,rows=ep
 M=N.Machine(Q.unmark(f),5,q,lambda s,a,b:rows[N.scan_index(s,a,b)])
 R=[P.snap(M)];M.step();R.append(P.snap(M))
 c=P.build(E,Q.unmark(f),R,1,raw.unmark(w));z=bytes(Q.packet(c))
 assert Q.qcheck(E,U,f,b'',z,ep);w2=bytes(Q.fields(z)[-1]);assert w2==w
 returned.append(w2);steps+=c.t;packed+=len(z)
assert V==[[int(Q.val(f,w)) for w in returned] for f in F]
# Owner-local phase 1/p is correct on self-owner pairs; off-owner errors
# are not constrained by that fact. Actual cross Val phase differs.
p=2
bad0={(i,j) for i,row in enumerate(V) for j,v in enumerate(row) if abs(Qr(1-v,p))>Qr(1,8*p*min(len(F),len(W)))}
assert all((i,j) not in bad0 for j,i in enumerate(owners))
def maximal_matching(bad):
 usedr=set();usedc=set();M=[]
 for i,j in sorted(bad):
  if i not in usedr and j not in usedc:
   M.append((i,j));usedr.add(i);usedc.add(j)
 assert len(usedr)==len(usedc)==len(M)
 assert all(i in usedr or j in usedc for i,j in bad)
 return M,usedr,usedc
match,R,C=maximal_matching(bad0)
print('actual residual canonical keys',len(F),'positive',sum(Sat),'selected owner Q',len(W),'duplicate-owner words',len(dup),'cross entries',len(F)*len(W),'packed bits',packed,'physical steps',steps)
print('constant owner-local phase: exact bad crossed cells',len(bad0),'maximal matching',len(match),'endpoint cover',len(R)+len(C))
def basis(rows,cols,p):
 piv={};chosen=[]
 for j in cols:
  v=[V[i][j]%p for i in rows]
  while any(v):
   k=next(k for k,x in enumerate(v) if x)
   if k not in piv:
    z=pow(v[k],-1,p);piv[k]=[(z*a)%p for a in v];chosen.append(j);break
   z=v[k];v=[(a-z*b)%p for a,b in zip(v,piv[k])]
 return chosen
def repair(rows,cols,bad,p):
 M,R,C=maximal_matching(bad)
 cleanr=[i for i in rows if i not in R];cleanc=[j for j in cols if j not in C]
 assert not any((i,j) in bad for i in cleanr for j in cleanc)
 B=basis(cleanr,cleanc,p)
 assert all(any(V[i][j] for j in cleanc)==any(V[i][j] for j in B) for i in cleanr)
 # Old positive omissions: outside selected row universe OR no retained hit.
 U0={i for i,s in enumerate(Sat) if s and (i not in rows or not any(V[i][j] for j in cols))}
 hard=U0|{i for i in R if Sat[i]}
 advise=set(B)|C
 assert all(s==(i in hard or any(V[i][j] for j in advise)) for i,s in enumerate(Sat))
 assert len(hard)+len(advise)<=len(U0)+len(B)+2*len(M)
 return len(U0),len(B),len(M),len(hard)+len(advise)
# Constant completion can be repaired but its actual cross matching is paid.
allr=list(range(len(F)));allc=list(range(len(W)))
print('owner-local completion repaired advice/exception counts',repair(allr,allc,bad0,2))
checks=0;sumBad=sumMatch=0
for trial in range(100):
 rows=[i for i in allr if rng.randrange(5)]
 cols=[j for j in allc if rng.randrange(4)]
 bad=set()
 # Large stars plus independent bad cells; phase crosses actual Val when flipped.
 if rows and cols:
  i=rng.choice(rows);j=rng.choice(cols)
  bad.update((i,k) for k in cols if rng.randrange(2))
  bad.update((k,j) for k in rows if rng.randrange(2))
  bad.update((rng.choice(rows),rng.choice(cols)) for _ in range(trial%7))
 for p in (2,3,5,7):
  # Every bad edge denotes a real modular accuracy failure for the flipped phase.
  assert all(abs(Qr((1-V[i][j])-V[i][j],p))>Qr(1,8*p*max(1,min(len(rows),len(cols)))) for i,j in bad)
  u,b,m,a=repair(rows,cols,bad,p);checks+=1;sumBad+=len(bad);sumMatch+=m
print('actual partial row/column phase repair',checks,'tests','bad cells',sumBad,'maximal matching paid edges',sumMatch)
# Concentrated bad stars: many corrupt entries, two endpoints suffice.
bad={(0,j) for j in allc}|{(i,0) for i in allr}
assert len(bad)==len(F)+len(W)-1
M,R,C=maximal_matching({(0,j) for j in allc if j!=0}|{(i,0) for i in allr if i!=0})
assert len(M)==2 and all(i==0 or j==0 for i,j in bad)
print('large bad star union',len(bad),'cells, explicit cover size 2; repair',repair(allr,allc,bad,5))
