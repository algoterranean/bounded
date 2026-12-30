from pathlib import Path
from promotion import *
src=Path('../../C2273_C2280/ROOT2279/control.py').read_text()
assert Path('trie_core.py').read_text()==src.split('def actual_w(F):')[0]+src[src.index('# States: initial'):src.index('def extract(Fs,')]
def enc(cs):return bytes(raw.encode(tuple(tuple(c) for c in cs)))
def unit(v,b):return enc((((v,b),),))
A=unit(0,1);UNSAT=enc(((),))
# True causal queries: stage1 changes raw key after stage0 promotion and
# uses its retained witness bit; stage2 aliases an owner that changes.
def q0(A,p):return A
def q1(A,p):
 s,w=p[0]
 return unit(1,raw.unmark(w)[0]) if s else unit(0,0)
def q2(A,p):return A if p[0][0] else unit(0,0)
def q3(A,p):
 if not p[1][0]:return UNSAT
 w=raw.unmark(p[1][1]);return unit(2,w[-1]) if p[0][0] else unit(1,w[-1])
queries=(q0,q1,q2,q3)
def terminal(ctx,i):
 # Actual code inspection: unary q header of serialized E, state ID
 # in final one-hot row of actual historical trace inside actual packet.
 q=ctx.E.index(0);fields=Q.fields(ctx.records[i]);t=Q.unpackint(fields[0]);trace=fields[2]
 n=len(raw.unmark(ctx.stages[i].F));off=(q+2)*N.width(q)+t*(q+2+n+2+15*(t+1))
 s=P.unhot(trace[off:off+q+2]);assert s in (q,q+1)
 assert bool(fields[1][0])==(s==q)
 return s==q
def e_alias(ctx):
 if not terminal(ctx,0) and not terminal(ctx,1) and not terminal(ctx,2):
  # Stage2 aliases q1. Candidate hits both identical raw keys.
  return bytes(Q.mark((0,)))
 return bytes()
def e_first(ctx):
 if not terminal(ctx,0) and terminal(ctx,1):
  return bytes(Q.mark((1,)))
 return bytes()
def e_new(ctx):
 if terminal(ctx,0) and not terminal(ctx,1):
  return bytes(Q.mark((0,1)))
 return bytes()
def e_last(ctx):
 if terminal(ctx,0) and terminal(ctx,1) and not terminal(ctx,3):
  paid=raw.unmark(Q.fields(ctx.records[1])[4]);assert paid[-1]==1
  return bytes(Q.mark((0,0,paid[-1])))
 return bytes()
ctx,events,vals=promote(A,queries,(e_alias,e_first,e_new,e_last))
assert tuple(e[1] for e in events)==(1,0,1,3),events
assert tuple(e[0] for e in events)==(0,6,10,14),events
assert tuple(s.owner for s in ctx.stages)==(0,1,0,3)
assert rank(ctx.stages)==15 and all(s.w and Q.val(s.F,s.w) for s in ctx.stages)
print('adaptive exact historical promotion ranks',tuple(e[0] for e in events),'owners',tuple(e[1] for e in events),'final',rank(ctx.stages),'native q',ctx.q,'code bits',len(ctx.E),'record bits',sum(map(len,ctx.records)))
# Explicit alias test: challenge extractor has a known valid candidate for
# owner0, designated function inspects actual alias record (not owner index).
A2=unit(0,0)
r,ev,v=promote(A2,(lambda A,p:A,lambda A,p:A,lambda A,p:UNSAT),(lambda c:bytes(Q.mark((0,))) if not terminal(c,1) else bytes(),))
assert rank(r.stages)==6 and ev[0][1]==0 and r.stages[1].owner==0 and r.stages[0].w==r.stages[1].w
# A true SAT query omitted by finite extractor family: same actual NO history
# passes invalid candidates but rejects independently supplied genuine witness.
A3=unit(0,1)
t,ev,v=promote(A3,(lambda A,p:A,), (lambda c:bytes(Q.mark((0,))),))
assert rank(t.stages)==0 and not ev
assert Q.qcheck(t.E,t.u,A3,bytes(Q.mark((0,))),t.records[0],t.parsed)
assert not Q.qcheck(t.E,t.u,A3,bytes(Q.mark((1,))),t.records[0],t.parsed)
print('duplicate owner and actual omitted-SAT NO challenge controls PASS','actual records',len(r.records)+len(t.records),'code bits',len(r.E)+len(t.E))

# Candidate genuinely generated from actual serialized machine header,
# not chosen by querying SAT or an out-of-band sign fixture.
code_hit=lambda c:bytes(Q.mark((c.E.index(0)%2,)))
z,ev,v=promote(A3,(lambda A,p:A,), (code_hit,))
assert ev and rank(z.stages)==1 and Q.val(A3,z.stages[0].w)
assert raw.unmark(z.stages[0].w)==(z.E.index(0)%2,) or list(raw.unmark(z.stages[0].w))==[z.E.index(0)%2]
print('actual code-header-derived witness promotion PASS','q',z.q,'record bits',sum(map(len,z.records)))
