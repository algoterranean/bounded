"""Actual K_lex proof receipts, prefix comparator contraction, deterministic tail derivation."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1985_C1992/G1988/check.py'
g={'__file__':str(p),'__name__':'lex_support'}
exec(p.read_text().split('S=dict(fixtures=')[0],g)
p=here.parents[1]/'C1985_C1992/D1986/proof_transport.py'
r={'__file__':str(p),'__name__':'proof_support'}
exec(p.read_text().split('rng=random.Random(1986)')[0],r)
a=g['a'];norm=g['normalize'];forward=g['forward'];back=g['back'];tidy=g['tidy'];gates=g['gates'];split=g['split'];P=r['P'];neg=r['neg'];cl=r['cl'];rng=random.Random(1996)
stats=dict(fixtures=0,lines=0,goals=0,comparators=0,tail_blocks=0,prefix_units=0,forged_reject=0)
def verify(p,goals):
 assert p.verify(goals);stats['lines']+=len(p.L);stats['goals']+=len(goals)
def less(C,w):
 n=len(w);D=list(C);D.append(tuple((n+i,1) for i in range(n)))
 for i,b in enumerate(w):
  if not b:D.append(((n+i,0),));continue
  D.append(((n+i,0),(i,0)))
  D.extend(((n+i,0),(j,w[j])) for j in range(i))
 return tuple(D)
def raw_clause_map(F,H,I,proof):
 # Derive original literal clauses directly on actual first n normalized coordinates.
 n,G,ua,bal,cp,us,rep=I;mp={v:i for i,v in enumerate(us)}
 reps={v:mp[cs[0]] for v,cs in cp.items()}
 C=a.parse(F);C0=tidy(C);E,G0=gates(C0+tuple(((j,0),(j,1)) for j in range(n)));E=tidy(E)
 N=max([n-1]+[v for c in E for v,b in c])+1
 U=[];unitmap=[]
 for c in E:
  if len(c)!=1:U.append(c);continue
  l=c[0];z=N;N+=1;unitmap.append((l,z))
  U.extend(((l,(z,1)),(l,(z,0)),(neg(l),(z,1))))
 for v,y in bal:U.extend((((v,1),(y,1)),((v,0),(y,0))))
 T,cp2=split(tuple(U));assert cp2==cp and tidy(tuple(tuple((mp[v],b) for v,b in c) for c in T))==a.parse(H)
 # Derive equality implications in actual final coordinate names.
 for v,cs in cp.items():
  if len(cs)==1:continue
  q=[mp[x] for x in cs];root=q[0]
  for k in range(2,len(q)):
   proof.res(proof.index(((root,0),(q[k-1],1))),proof.index(((q[k-1],0),(q[k],1))),(q[k-1],1))
  for k in range(len(q)-2,0,-1):
   proof.res(proof.index(((q[k],0),(q[k+1],1))),proof.index(((q[k+1],0),(root,1))),(q[k+1],1))
 # Reconstruct every actual pre-split clause in representative names.
 used={}
 for c in U:
  q=[]
  for v,b in c:
   j=used.get(v,0);used[v]=j+1;copy=cp[v][j if len(cp[v])>1 else 0];q.append((mp[copy],b))
  cur=proof.index(q)
  for (v,b),l in zip(c,q):
   t=(reps[v],b)
   if t!=l:cur=proof.res(cur,proof.index((neg(l),t)),l)
  assert proof.L[cur][2]==cl(tuple((reps[v],b) for v,b in c))
 # Derive old units and gate reverse expansions.
 for l,z in unitmap:
  L=(reps[l[0]],l[1]);A=(reps[z],1)
  proof.res(proof.index((L,A)),proof.index((L,neg(A))),A)
 q=0
 for c in C0:
  if len(c)<=3:continue
  cur=proof.index(((reps[G0[q+len(c)-2][4]],1),))
  for v,b,y,t,z in reversed(G0[q:q+len(c)-1]):
   L=(reps[v],b);R=(reps[y],t);Z=(reps[z],1)
   cur=proof.res(cur,proof.index((L,R,neg(Z))),Z)
  q+=len(c)-1
 goals=[]
 for c in C:
  s=cl(c);l=next((l for l in s if neg(l) in s),None)
  goals.append((proof.taut(s,l) if l is not None else proof.index(s),s))
 return goals
def forward_receipts(F,H,I,w):
 n,G,ua,bal,cp,us,rep=I;C=a.parse(F)
 E=r['gates_pair'](tidy(C)+tuple(((j,0),(j,1)) for j in range(n)));E=tidy(E)
 N=max([n-1]+[v for c in E for v,b in c])+1
 U=[];units=[]
 for c in E:
  if len(c)!=1:U.append(c);continue
  L=c[0];A=(N,1);N+=1;units.append((A,))
  U.extend(((L,A),(L,neg(A)),(neg(L),A)))
 f=P(tuple(E)+tuple(units));fg=[]
 for c in U:
  if cl(c) in f.A:idx=f.index(c)
  else:
   parent=next(i for i,x in enumerate(f.A) if x<=cl(c))
   idx=f.weak(parent,c)
  fg.append((idx,c))
 verify(f,fg)
 for v,y in bal:U.extend((((v,1),(y,1)),((v,0),(y,0))))
 T=r['split_pair'](tuple(U));mp={v:i for i,v in enumerate(us)}
 assert tidy(tuple(tuple((mp[v],b) for v,b in c) for c in T))==a.parse(H)
 z=tuple(a.unmark(forward(I,a.mark(w))));m=len(z)
 # Source old comparator on original bits in first positions, remap only selector IDs.
 oldtail=less(C,w)[len(C):]
 oldtail=tuple(tuple((v if v<n else m+v-n,b) for v,b in c) for c in oldtail)
 newtail=less(a.parse(H),z)[len(a.parse(H)):]
 f=P(oldtail+tuple(((m+i,0),) for i in range(n,m)));fg=[]
 for c in newtail:
  if cl(c) in f.A:idx=f.index(c)
  else:
   parent=next(i for i,x in enumerate(f.A) if x<=cl(c))
   idx=f.weak(parent,c)
  fg.append((idx,c))
 verify(f,fg)
def comparator(F,H,I,w):
 z=tuple(a.unmark(forward(I,a.mark(w))));n=len(w);m=len(z)
 CC=a.parse(H);L=less(CC,z);p=P(L)
 goals=raw_clause_map(F,H,I,p)
 # Compute an actual unit-propagation proof from H plus original-prefix units.
 # It must derive every forced extension bit on this actual input.
 known={j:w[j] for j in range(n)};steps=[]
 while len(known)<m:
  changed=False
  for c in CC:
   if any(j in known and known[j]==b for j,b in c):continue
   u=[(j,b) for j,b in c if j not in known]
   if len(u)==1:
    j,b=u[0];assert z[j]==b;known[j]=b;steps.append((c,(j,b)));changed=True
  assert changed
 assert all(known[j]==z[j] for j in range(m));stats['prefix_units']+=len(steps)
 # Under tail selector s_i, every original prefix bit forced by its Less clause.
 for i in range(n,m):
  s=(m+i,0)
  if not z[i]:p.index((s,));continue
  units={j:p.index((s,(j,w[j]))) for j in range(n)}
  for c,l in steps:
   cur=p.weak(p.index(c),cl(c)|{s})
   for v,b in c:
    if (v,b)==l:continue
    cur=p.res(cur,units[v],(v,b))
   units[l[0]]=cur
   assert p.L[cur][2]==cl((s,l))
  k=p.res(units[i],p.index((s,(i,0))),(i,1));assert p.L[k][2]==cl((s,))
  stats['tail_blocks']+=1
 # resolve away all tail selectors; first n selectors remain at actual fresh names m+i.
 cur=p.index(tuple((m+i,1) for i in range(m)))
 for i in range(n,m):cur=p.res(cur,p.index(((m+i,0),)),(m+i,1))
 target=[]
 for c in less(a.parse(F),w):
  c=tuple((v if v<n else m+v-n,b) for v,b in c)
  if c==tuple((m+i,1) for i in range(n)):i=cur
  else:i=next((idx for idx,cc in goals if cl(c)==cl(cc)),None) if all(v<n for v,b in c) else None
  if i is None:i=p.index(c)
  target.append((i,c))
 verify(p,target);stats['comparators']+=1
 # Corruption of final derivation rejected.
 if p.L[-1][0]=='res':
  old=p.L[-1];p.L[-1]=('res',(len(p.L),0,(0,1)),old[2]);assert not p.verify(target);p.L[-1]=old;stats['forged_reject']+=1
for i in range(22):
 n=rng.randint(1,5);w=tuple(rng.randrange(2) for _ in range(n));C=[]
 for _ in range(rng.randrange(1,7)):
  V=rng.sample(range(n),rng.randrange(1,n+1));c=[(v,rng.randrange(2)) for v in V]
  if not any(w[v]==b for v,b in c):c[0]=(c[0][0],w[c[0][0]])
  C.append(tuple(c))
 C.append(((n-1,0),(n-1,1)));F=a.encode(tuple(C));H,I=norm(F);assert I
 p=P(a.parse(H));verify(p,raw_clause_map(F,H,I,p));stats['fixtures']+=1
 forward_receipts(F,H,I,w)
 comparator(F,H,I,w)
print(stats,'stage receipts',r['cnt'])
