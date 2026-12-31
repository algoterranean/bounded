"""Literal historical finite dictionary terminal teacher and hidden
intermediate bit fixture. No full watchdog O compiler claimed."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def raw(C):return tuple(N.encode_formula(C))
def good(F,w):return bool(N.raw_verify(F,w))
def actual_run(E,F):
    p=N.parse(E,5);assert p is not None
    q,table=p;M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
    rows=[Q.snap(M)]
    while M.s<q:
        M.step();rows.append(Q.snap(M))
    return M,rows,p

def trie(roster):
    pref=[()];seen={()}
    for F in roster:
        for i in range(1,len(F)+1):
            z=F[:i]
            if z not in seen:seen.add(z);pref.append(z)
    # State0 starts at left boundary; states1..len(pref) prefix; sink.
    idx={p:i+1 for i,p in enumerate(pref)};sink=len(pref)+1;q=sink+1
    rows=[]
    for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
        if s==0:dest=idx[()] if a==0 else sink;mv=2
        elif a==3:
            dest=q if s!=sink and roster.get(pref[s-1],False) else q+1;mv=1
        elif a in (1,2):
            dest=idx.get(pref[s-1]+(a-1,),sink) if s!=sink else sink;mv=2
        else:dest=sink;mv=2
        rows.append(N.Row(dest,tuple(w)+(mv,)+(1,)*5))
    return N.serialize(rows,q,5)

src=[[[ (0,0)]], [[(0,1)]], [[(0,0)],[(0,1)]], [[]],
     [[(0,0)],[(1,1)]], [[(0,0),(0,1)]], []]
Flist=[raw(C)for C in src]+[(0,),(1,), (0,1)]
widths=[max((i+1 for c in C for i,_ in c),default=0) for C in src]+[0,0,0]
wit={}
for F,n in zip(Flist,widths):
    w=next((a for a in product((0,1),repeat=n)if good(F,a)),None)
    wit[F]=w
roster={F:w is not None for F,w in wit.items()}
E=trie(roster)
checks=corrupt=tc=0
for F,w in wit.items():
    M,rows,p=actual_run(E,F);yes=w is not None;n=len(F)
    assert M.t==n+2 and (M.s==M.q)==yes
    rec=Q.build(E,F,rows,1,w)
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(()),rec,p)
    checks+=1
    # Q YES works for every submitted challenge, NO only invalid (all
    # assignments invalid for actual negative inputs of this fixture).
    for a in ((),(0,),(1,),(0,1),(1,0)):
        assert yes or not good(F,a)
        assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(a),rec,p)
        checks+=1
    rec.trace.pop();assert not Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(()),rec,p);corrupt+=1
    tc+=M.t
print('actual finite raw dictionary',len(wit),'positive',sum(roster.values()),'code bits',len(E),
      'complete degree1 Q checks',checks,'truncated rejects',corrupt,'total elapsed',tc)

# Same normalized compact endpoint data but hidden intermediate bit:
# use actual unit sign polarity bit at fixed read position.
f=raw([[(0,0)]]);g=raw([[(0,1)]])
assert len(f)==len(g)
off=next(i+1 for i,(x,y) in enumerate(zip(f,g))if x!=y)
# off physical moves, at head off write observed bit then scrub, rewind
# while retaining same terminal sign. At checkpoint elapsed off+1.
q=2*off+2;rows=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    if s<off:mv=2;wr=w[0]
    elif s==off:mv=1;wr=int(a==2)
    elif s==off+1:mv=0;wr=0
    else:mv=0;wr=0
    rows.append(N.Row(s+1,(wr,*w[1:],mv,1,1,1,1,1)))
E2=N.serialize(rows,q,5);hidden=[];summaries=[]
for F,a in ((f,(0,)),(g,(1,))):
    M,h,p=actual_run(E2,F);t=M.t;n=len(F)
    assert t==q and M.s==q and M.h==0 and all(not any(z.values())for z in M.tapes)
    rec=Q.build(E2,F,h,2,a)
    assert Q.check_q(E2,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,p)
    hdr=(q+2)*N.width(q);row=q+2+n+2+15*(t+1)
    # Exact historical row index; low bit of work tape0 cell0.
    j=hdr+(off+1)*row+(q+2+n+2+5*(t+1))+1
    bit=int(rec.trace[j]);assert bit==F[off-1]
    hidden.append(bit);summaries.append((bytes(rec.trace[:hdr+row]),bytes(rec.trace[hdr+t*row:]),bytes(rec.clock)))
assert hidden[0]!=hidden[1] and summaries[0]==summaries[1]
print('scrubbed actual native intermediate checkpoint row',off+1,'true packed bit index',j,
      'same header initial terminal clock',summaries[0]==summaries[1],'hidden bits',hidden,'actual Q checks',2)
# No computational hardness follows from this tiny fixture; the external
# diagonal language explains why general compact bit access fails.
arith=0
for A,k,M in product(range(1,4),range(3,8),range(2,5)):
    if k<A:continue
    B=M**(16*A)
    for b in (B,B+1):
        u=b**k;v=b**k;h=8*k
        assert u*v*b**A*M**(A*(h+1))<=b**h
        arith+=1
print('explicit predecessor length/cap budget comparisons',arith)
