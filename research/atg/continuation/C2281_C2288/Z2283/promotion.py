"""Fixed finite causal query schedule with actual historical native Q records."""
from dataclasses import dataclass
from typing import Optional
from trie_core import Q,N,P,raw,compile_trie,run

@dataclass(frozen=True)
class Stage:
 F:bytes
 w:Optional[bytes]
 owner:int
 @property
 def public(self):return self.w is not None, self.w if self.w is not None else bytes()

@dataclass
class Context:
 A:bytes
 E:bytes
 u:bytes
 stages:tuple
 records:tuple
 q:int
 parsed:tuple

def plan(A,queries,keep=()):
 stages=[];owners={}
 for i,query in enumerate(queries):
  F=bytes(query(A,tuple(s.public for s in stages)))
  if raw.parse(F) is None:raise ValueError('queried formula not legal')
  if F in owners:
   o=owners[F];s=Stage(F,stages[o].w,o)
  else:
   o=i;owners[F]=i
   w=keep[i].w if i<len(keep) else None
   if w is not None and not Q.val(F,w):raise ValueError('retained witness not actual')
   s=Stage(F,w,o)
  if i<len(keep) and s!=keep[i]:raise ValueError('causal prefix or ownership changed')
  stages.append(s)
 return tuple(stages)

def build(A,stages):
 Fs={tuple(Q.unmark(s.F)): tuple(Q.unmark(s.w)) if s.w is not None else None for i,s in enumerate(stages) if s.owner==i}
 # first owner has unique global raw key; duplicate stages reuse same code/physical history.
 assert len(Fs)==sum(s.owner==i for i,s in enumerate(stages))
 E,q,rows=compile_trie(Fs,0);E=bytes(E);ep=(q,rows);u=bytes(Q.mark((1,)));rec={}
 for F,w in Fs.items():
  H=run(F,q,rows);z=bytes(Q.packet(P.build(E,F,H,1,w)))
  assert len(H)-1==len(F)+2 and H[-1][1]==q+(w is None)
  assert Q.qcheck(E,u,Q.mark(F),bytes(),z,ep)
  rec[bytes(Q.mark(F))]=z
 return Context(A,E,u,stages,tuple(rec[s.F] for s in stages),q,ep)

def rank(stages):
 z=0
 for s in stages:z=2*z+int(s.w is not None)
 return z

def promote(A,queries,extractors):
 k=len(queries);keep=();previous=-1;events=[]
 for _ in range(1<<k):
  stages=plan(A,queries,keep);r=rank(stages)
  assert r>previous;previous=r
  ctx=build(A,stages)
  values=[]
  for f in extractors:
   w=bytes(f(ctx))
   if any(x not in (0,1) for x in w):raise ValueError('extractor not a word')
   values.append(w)
  hits=[]
  for i,s in enumerate(stages):
   if s.w is None:
    for j,w in enumerate(values):
     if Q.val(s.F,w):hits.append((s.owner,i,j,w))
  if not hits:
   for s,z in zip(stages,ctx.records):
    for w in values+( [bytes()] if not values else []):
     assert Q.qcheck(ctx.E,ctx.u,s.F,w,z,ctx.parsed)
   return ctx,tuple(events),tuple(values)
  o,i,j,w=min(hits,key=lambda t:t[:3]);s=stages[o]
  assert s.owner==o and s.w is None and Q.val(s.F,w)
  events.append((r,o,i,j,tuple(x.owner for x in stages)))
  keep=stages[:o]+(Stage(s.F,w,o),)
 raise AssertionError('finite sign rank exhausted')
