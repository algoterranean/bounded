"""Actual local extraction from global matching refutation + complement data."""
from pathlib import Path
from itertools import product,combinations
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3281_C3288/G3284'))
# Prior role exact source definitions plus its sealed controls (diagnostics).
from controls import MatchCNF,matching,threshold,Proof,from_signed,raw,g,real_reply,carrier,N,check_er_native,encode_proof,O
sys.path.insert(0,str(B/'C3273_C3280/A3278'))
from seed import State,pullback,parse_raw,rup
imgs=tuple(g(s)for s in product((0,1),repeat=3))
outs=tuple(b for b in product((0,1),repeat=4)if b not in imgs)
# Uniform sparse transversal S, but NOT complete bipartite:
# every 2 of N={0,1,2} match S={0,1}; complement can use 3 or 4.
adj=((0,1),(1,2),(1,3,4));bs=(outs[0],outs[1],imgs[0],imgs[1],imgs[2])
ell,c=threshold(adj[:2],3);assert ell==2
for H in combinations(range(3),2):assert matching(adj[:2],set(H)) is not None
G=MatchCNF(adj,bs);F=tuple(G.raw)+(1,)
L=MatchCNF(adj[:2],bs[:3]);LR=tuple(L.raw)+(1,)
# Actual complement matching certificate: demand 2→3, actual positive preimage.
assert 3 in adj[2] and bs[3]==g(bs[3][:-1])
# Distinct local/outer neighbors. Actual global max matching has deficiency one.
available={2,3,4};assert matching(adj,available) is None
assert matching((adj[1],adj[2]),available)==(2,3)
# Actual historical full ER refutation.
P0=Proof(G.rows,-1)
for (i,y),v in G.edges.items():
    if y in (0,1):P0.rup((-v,))
cur=P0.rup(())
# Deliberately include one genuine outside-lane extension and resolution reuse
# in the input proof so copy map is not an empty proof clip.
q=P0.add((G.edges[2,3],),['w',cur,[G.edges[2,3]]])
r=P0.add((-G.edges[2,3],),['w',cur,[-G.edges[2,3]]])
cur=P0.res(q,r,G.edges[2,3])
pf=encode_proof(P0.rec,cur);assert check_er_native(F,pf)
# Constant substitution via real ER extension c0 = x and not x.
P=State(LR);z=P.n+1;u=P.emit(('e',z,1,-1));nu=P.emit(('s',u,u+1,1,frozenset((-z,))))
mp=[]
for y,b in enumerate(bs):
    for i,v in enumerate(b):mp.append(1+y*G.w+i if y<3 else (-z if v else z))
for (i,y),v in G.edges.items():
    assert v==len(mp)+1
    mp.append(L.edges[i,y] if i<2 else (-z if y==3 else z))
assert len(mp)==State(F).n
refs=[]
for C in parse_raw(F):
    M=frozenset(mp[x-1] if x>0 else -mp[-x-1] for x in C)
    refs.append(rup(P,M,range(len(P.db))))
seed=encode_proof(P.records,refs[0]);out=pullback(LR,seed,F,pf,mp,refs)
assert out and check_er_native(LR,out[0]) and not check_er_native(LR,out[0][:-1])
assert all(P.db[i]==frozenset(mp[x-1] if x>0 else -mp[-x-1] for x in C)
           for i,C in zip(refs,parse_raw(F)))
# Native actual positive counterfactuals: all 2-subsets of S supported,
# fixed complement remains valid even with cross edge into S switched off.
E,ep=carrier((0,1),outs[0]);qcount=0
for H in combinations(range(3),2):
    bs2=list(bs)
    for i,y in enumerate(H):bs2[y]=imgs[3+i]
    gg=MatchCNF(adj,bs2);m=matching(adj[:2],set(H))+(3,)
    a=gg.assign(m);assert N.raw_verify(gg.raw,a)
    _,ok=real_reply(E,ep,3,gg.raw,a);assert ok;qcount+=1
print('G3292 sparse uniform threshold',ell,'flow certificates',len(c),'positive complement Q',qcount,
      'global/local raw',len(F),len(LR),'full proof',len(pf),'seed',len(seed),
      'pulled proof',len(out[0]),'initial refs',len(refs),'new/colliding records',out[2],out[1],flush=True)
# NEW strongest extraction: bounded-deficit matching, one ordinary augmenting
# path on the FULL graph locates an absent output without testing negatives.
from collections import deque
def augment_full(adj,M):
    """Return terminal right y and enlarged matching; actual BFS, no range tests."""
    rev={y:i for i,y in M.items()};assert len(rev)==len(M)
    prev={('L',i):None for i in range(len(adj)) if i not in M}
    todo=deque(prev)
    end=None
    while todo and end is None:
        z=todo.popleft();h,i=z
        if h=='L':
            for y in adj[i]:
                w=('R',y)
                if y==M.get(i) or w in prev:continue
                prev[w]=z
                if y not in rev:end=w;break
                todo.append(w)
        else:
            w=('L',rev[i])
            if w not in prev:prev[w]=z;todo.append(w)
    assert end is not None
    path=[];z=end
    while z is not None:path.append(z);z=prev[z]
    path=path[::-1];assert path[0][1] not in M
    new=dict(M)
    for a,b in zip(path[::2],path[1::2]):
        assert a[0]=='L' and b[0]=='R'
        new[a[1]]=b[1]
    assert len(new)==len(M)+1 and len(set(new.values()))==len(new)
    assert all(y in adj[i]for i,y in new.items())
    assert all(b[1] in rev for b in path[1:-1:2]) and end[1] not in rev
    return end[1],new,path
adj2=((0,), (0,1), (1,2));M={1:0,2:1}
terminal,new,path=augment_full(adj2,M)
assert terminal==2 and len(path)==6 and new=={0:0,1:1,2:2}
bs2=(imgs[0],imgs[1],outs[0])
assert all(bs2[y]==g(bs2[y][:-1]) for y in M.values())
G2=MatchCNF(adj2,bs2);PR=Proof(G2.rows,-1);cl=PR.rup(())
p2=encode_proof(PR.rec,cl);assert check_er_native(tuple(G2.raw)+(1,),p2)
a=G2.assign(tuple(new[i]for i in range(3)))
_,ok=real_reply(E,ep,3,G2.raw,a);assert not ok
G3=MatchCNF(adj2,(imgs[0],imgs[1],imgs[2]));a=G3.assign(tuple(new[i]for i in range(3)))
_,ok=real_reply(E,ep,3,G3.raw,a);assert ok
# Every actual deletion set with blocked full matching; enumerate maximum
# positive partial matchings, not a search assumed in the extraction algorithm.
tested=0
for bits in product((0,1),repeat=5):
    pos={i for i,b in enumerate(bits)if b}
    best=[]
    for vals in product(*[(None,)+tuple(nb)for nb in adj]):
        M0={i:y for i,y in enumerate(vals)if y is not None}
        if len(set(M0.values()))!=len(M0)or not set(M0.values())<=pos:continue
        if not best or len(M0)>len(best[0]):best=[M0]
        elif len(M0)==len(best[0]):best.append(M0)
    if len(best[0])==len(adj):continue
    for M0 in best:
        y,m1,pp=augment_full(adj,M0);assert y not in pos
        assert set(m1.values())-{y}<=pos;tested+=1
print('G3292 augmenting path length',len(path),'actual terminal',terminal,'global proof bits',len(p2),
      'actual before/after Q',2,'maximum partial extraction controls',tested,flush=True)
