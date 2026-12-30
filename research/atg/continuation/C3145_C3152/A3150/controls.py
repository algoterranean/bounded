from pathlib import Path
from itertools import product
import random
from refine import *
base=Path(__file__).resolve().parents[2]
src=(base/'C3137_C3144/A3142/controls.py').read_text()
exec(compile(src[:src.index('m=1;n=4;s=3')],'summary3142','exec'),globals())

# Mechanical refinement from concrete legal receipt descriptor, with no
# parity feature supplied. History includes all first selected free bits.
m=1;n=4;s=2
first=graft(onehot(n),taut(s));E=code(1,True);p=N.parse(E,5)
obs={};edges={};phys={};rawlen={};passes=bad=allval=0
for i in range(n):
    for tail in product(range(2),repeat=s):
        h=('first',i,tail);obs[h]=('live',);edges[h]=[]
        z=packet(E,p,first,m,bits(1<<i,n)+list(tail),True)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([]),z,p);passes+=1
        F2,extra=make_second(n,(i,parity(tail)),tail)
        rawlen[h]=len(F2)
        for j in range(n):
            a=bits(1<<j,n)+[0]*extra
            z2=packet(E,p,F2,m,a,True)
            ok=Q.check_q(E,Q.mark(F2),Q.mark([1]*m),Q.mark([]),z2,p)
            # Check actual semantic legality over every free padding
            # extension, not just the chosen representative.
            vals=[N.raw_verify(F2,bits(1<<j,n)+list(u))
                  for u in product(range(2),repeat=extra)]
            assert all(v==ok for v in vals);allval+=len(vals)
            if not ok:bad+=1;continue
            passes+=1
            t=('done',i,tail,j)
            # Actual selected result is read from actual Q, not a teacher's
            # separately supplied candidate. Canonical leaf output only.
            a2=Q.unmark(z2.assignment);mask=sum(b<<k for k,b in enumerate(a2[:n]))
            h1=Q.unmark(z.assignment);firstmask=sum(b<<k for k,b in enumerate(h1[:n]))
            obs[t]=('done',(firstmask|mask,parity(h1[n:])))
            edges[t]=[];edges[h].append((j,t));phys[h,j,t]=(F2,a,z2)

q,qo,qe,lifts,rounds=refine(obs,edges)
assert verify_partition(obs,edges,q)
active=[h for h in obs if h[0]=='first']
ends=[h for h in obs if h[0]=='done']
# Parity not supplied as a LIVE observation; computed quotient matches it.
for h in active:
    for g in active:
        assert (q[h]==q[g])==((h[1],parity(h[2]))==(g[1],parity(g[2])))
# Forgetting parity gives a canonical right inverse but fails exact backlift.
badq={h:('live',h[1]) if h in active else obs[h] for h in obs}
assert not verify_partition(obs,edges,badq)
# Check exact actual physical Q receipt for every advertised class edge
# from EVERY actual state. Payload not replaced by class representative.
for (h,a,c),t in lifts.items():
    F2,w,z2=phys[h,a,t]
    assert Q.check_q(E,Q.mark(F2),Q.mark([1]*m),Q.mark([]),z2,p)
    assert tuple(Q.unmark(z2.assignment))==tuple(w)
    assert rawlen[h]==len(F2)
fibers={q[h]:{rawlen[g] for g in active if q[g]==q[h]} for h in active}
# Even parity fiber contains weight zero/two (distinct raws); odd has one.
assert any(len(v)>1 for v in fibers.values())
menu=sorted({o[1] for o in qo.values() if o[0]=='done'})
assert len(menu)==10
z0=packet(E,p,first,m,rep_body(n,s,(0,0)),True)
D=descriptor(m,z0)
pos=N.encode_formula([[(0,True)],[(2,True)],[(n,False)]])
neg=N.encode_formula([[(0,True)],[(1,True)],[(2,True)],[(n,True),(n,False)]])
menutests=known=0;maxraw=0
for i,C in enumerate((pos,neg)):
    B,G,W,ok=block(m,D,C);F=graft(B,C);maxraw=max(maxraw,len(F))
    vals=[N.raw_verify(F,G+bits(mask,n)+[b]) for mask,b in menu]
    assert any(vals)==(i==0);menutests+=len(vals)
    assert N.raw_verify(F,G+[1]*n+[0]);known+=1
print('literal Q descriptor',len(obs),'states',len(active),'live',len(ends),'terminal',
      'actual legal edges',len(phys),'Q pass',passes,'Q reject',bad,'every-fiber Q recheck',len(lifts),
      'all free padding Val',allval)
print('refinement rounds',rounds,'live classes',len({q[h] for h in active}),
      'terminal menu',len(menu),'distinct raw lengths per live class',sorted(map(len,fibers.values())),
      'actual menu Val',menutests,'actual known Val',known,'max raw',maxraw)

# Exhaustively confirm coarsest claim among ALL partitions for random tiny
# cyclic/nondeterministic descriptors. Canonical partition generator.
def parts(n):
    def rec(p):
        if len(p)==n:yield p;return
        for k in range(max(p,default=-1)+2):yield from rec(p+[k])
    yield from rec([])
rng=random.Random(3150);graphs=valid=0
for size in range(1,7):
    for _ in range(15):
        O={i:rng.randrange(2) for i in range(size)}
        T={i:[(a,j) for a in range(2) for j in range(size) if rng.randrange(5)==0] for i in O}
        Q0,_,_,_,rs=refine(O,T);graphs+=1
        for P0 in parts(size):
            if verify_partition(O,T,P0):
                valid+=1
                assert all(P0[i]!=P0[j] or Q0[i]==Q0[j] for i in O for j in O)
print('cyclic descriptor coarsest tests',graphs,'all adequate partitions',valid)
