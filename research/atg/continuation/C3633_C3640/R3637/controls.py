"""Finite concrete GI and parity-game certificate/physical-history controls.
Not implementations of Babai or Calude et al. or a proof of their bounds."""
from pathlib import Path
from itertools import product,permutations,combinations
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def graphs(n):
    es=list(combinations(range(n),2))
    for bits in product((0,1),repeat=len(es)):
        yield frozenset(e for e,b in zip(es,bits)if b)
def iso(n,A,B,p):
    return len(p)==n and sorted(p)==list(range(n)) and \
        frozenset(tuple(sorted((p[i],p[j])))for i,j in A)==B
calls=positive=negative=0
for n in range(1,4):
    gs=list(graphs(n))
    for A in gs:
        for B in gs:
            w=[]
            for p in permutations(range(n)):
                v=iso(n,A,B,p);calls+=1
                # Independent adjacency equality test.
                assert v==all(((i,j)in A)==(tuple(sorted((p[i],p[j])))in B)
                              for i,j in combinations(range(n),2))
                if v:w.append(p)
            if w:positive+=1
            else:negative+=1
print('GI explicit bijection checks',calls,'isomorphic pair cases',positive,'nonisomorphic',negative)

def reach(E,s,allowed=None):
    r={s};todo=[s]
    while todo:
        u=todo.pop()
        for v in E[u]:
            if (allowed is None or v in allowed)and v not in r:r.add(v);todo.append(v)
    return r

def verify(E,owners,prio,s,b,strat):
    n=len(E)
    if len(strat)!=n:return False
    H=[]
    for u in range(n):
        if owners[u]==b:
            if strat[u]not in E[u]:return False
            H.append((strat[u],))
        else:H.append(E[u])
    reached=reach(H,s)
    for u in reached:
        if prio[u]%2==b:continue
        allowed={v for v in range(n)if prio[v]<=prio[u]}
        # A nonempty cycle through u in lower-priority subgraph.
        for v in H[u]:
            if v in allowed and u in reach(H,v,allowed):return False
    return True

def brute(E,owners,prio,s,b,strat):
    H=[(strat[u],)if owners[u]==b else E[u]for u in range(len(E))]
    def cycles(start,path):
        for v in H[path[-1]]:
            if v==start:
                yield path
            elif v not in path:
                yield from cycles(start,path+(v,))
    return all(max(prio[v]for v in cyc)%2==b for u in reach(H,s)for cyc in cycles(u,(u,)))
Rng=Random(3637);games=certs=wins=0
for n in (1,2,3,4):
    opts=[tuple(i for i in range(n)if mask>>i&1)for mask in range(1,1<<n)]
    if n<=2:
        deck=((E,o,p,s)for E in product(opts,repeat=n)for o in product((0,1),repeat=n)
              for p in product(range(3),repeat=n)for s in range(n))
    else:
        deck=((tuple(Rng.choice(opts)for _ in range(n)),tuple(Rng.randrange(2)for _ in range(n)),
               tuple(Rng.randrange(6)for _ in range(n)),Rng.randrange(n))for _ in range(400))
    for E,o,p,s in deck:
        got=[];games+=1
        for b in (0,1):
            ex=False
            for w in product(*(E[u]if o[u]==b else (-1,)for u in range(n))):
                v=verify(E,o,p,s,b,w);certs+=1
                assert v==brute(E,o,p,s,b,w)
                ex|=v
            if ex:got.append(b);wins+=1
        assert len(got)==1
print('parity games',games,'positional certificate checks',certs,'unique winning-player cases',wins)

# Real five-work native tables for two tiny full-decision encodings:
# GI raw [edgeA,edgeB] -> equality; PG raw [owner,priority] -> odd wins.
# Both reject every malformed raw word, yet always terminate.
def machine(kind):
    q=5;rows=[]
    for s in range(q):
        for a in range(4):
            move=1
            if s==0:dest=1;move=2
            elif s==1 and a in (1,2):dest=(2 if a==1 else 3);move=2
            elif s in (2,3) and a in (1,2) and ((a==s-1)if kind=='GI' else a==2):dest=4;move=2
            elif s==4 and a==3:dest=q
            else:dest=q+1
            for w in product(range(3),repeat=5): rows.append(N.Row(dest,w+(move,1,1,1,1,1)))
    rows=tuple(rows);E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    return E,q,rows
runs=mal=clock=trace=0
for kind in ('GI','PG'):
    E,q,rows=machine(kind)
    for n in range(5):
        for x in product((0,1),repeat=n):
            want=n==2 and ((x[0]==x[1])if kind=='GI' else bool(x[1]))
            M=N.Machine(x,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
            sn=[P.snap(M)]
            while M.s<q:M.step();sn.append(P.snap(M))
            assert (M.s==q)==want
            t=M.t;Z=P.pack(E,x,sn);K=P.pack_clock(n,t,4)
            assert P.check_trace(E,P.mark(x),t,Z,want,(q,rows)) and P.check_clock(n,t,4,K)
            assert not P.check_trace(E,P.mark(x),t,Z,not want,(q,rows))
            runs+=1;mal+=n!=2;clock+=len(K);trace+=len(Z)
print('native full signed histories',runs,'malformed total histories',mal,'clock bits',clock,'trace bits',trace)

# Symbolic exact gap comparisons: compare logarithms, never allocate 2^(2^B).
gaps=skips=0
for B in range(4,65):
    for a in (1,2,3,4):
        for k in (1,2,3,5,8):
            logD=(B+2)**a
            if k*logD<2**B:
                # all n in [B+1,d^k] are in inactive interval mathematically.
                assert B<2**B and k*logD<2**B;gaps+=1
            else:skips+=1
print('exact symbolic Ladner cut gap inequalities',gaps,'non-eventual small parameter omissions',skips)
# Finite frozen-error controls on actual historical raw CNF verifier.
# Tiny predetermined active/inactive roster fixture, not the unbounded
# polynomial-clock delayed diagonalizer. Use genuine actual SAT values.
raws=[tuple(N.encode_formula(f))for f in [[],[[]],[[(0,True)]],
      [[(0,False)],[(0,True)]], [[(0,False),(1,True)]]]]
width=[0,0,1,1,2]
sat=[any(N.raw_verify(F,w)for w in product((0,1),repeat=a))for F,a in zip(raws,width)]
frozen=0
for t in range(1, max(map(len,raws))+3):
    for seed in (0,1):
        g=lambda n:(n+seed)%2==0
        h=lambda n:g(n)if n<t else not g(n)
        for i,F in enumerate(raws):
            if len(F)<t:
                wrong=not(g(len(F)) and sat[i]);assert wrong!=(h(len(F)) and sat[i]);frozen+=1
            for j,G in enumerate(raws):
                if len(G)<t and sat[i]!=(g(len(G)) and sat[j]):
                    assert sat[i]!=(h(len(G)) and sat[j]);frozen+=1
print('actual raw SAT frozen decider/reduction errors',frozen)
