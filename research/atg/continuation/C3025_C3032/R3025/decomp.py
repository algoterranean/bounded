"""Actual shared-a proof decomposition, one full witness per visible tuple.
Native ER/EF local cover proofs and exact syntactic residue checking."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2537_C2544/R2537'),str(R/'C2537_C2544/D2538'),str(R/'C2001_C2008/G2004')]
import native_prefix as P
import ef_signed as E
import packed_q as Q
N=Q.N
def bits(x,k):return tuple(bool(x>>i&1) for i in range(k))
def cl(xs):return frozenset(xs)
def lits(c):return sorted(v+1 if b else -v-1 for v,b in c)
def fbd(x):return cl((i,not b) for i,b in enumerate(bits(x,4)))
def restrict(F,env):
    return tuple(cl((v,b) for v,b in c if v not in env)
                 for c in F if not any(v in env and env[v]==b for v,b in c))
def private(F):return set(v for c in F for v,b in c if v>=4)
class PureRUP(P.ER):
    def __init__(self,cnf,nvars):
        self.n=nvars;self.input_n=nvars;self.cnf=[tuple(sorted(set(c),key=lambda x:(abs(x),x))) for c in cnf]
        self.db=[];self.occ=defaultdict(list);self.units=[];self.idx={}
        self.rec=[];self.gates={};self.stats=defaultdict(int)
        for c in self.cnf:self.add(c)
guard=(cl([(0,True)]),)+tuple(cl([(1,b),(j,not b)]) for b in (False,True) for j in (2,3))
def cover(F,terms):
    H=F+guard+tuple(cl((v,not b) for v,b in t.items()) for t in terms)
    D=PureRUP([lits(c) for c in H],max(v for c in H for v,b in c)+1)
    D.rup((2,));D.rup((-2,));D.rup(())
    rec,end=P.expand(D,D.idx[()]);raw=P.raw([sorted(c) for c in H]);er=P.encode_proof(rec,end)
    assert P.check_er_native(raw,er);ef=E.convert(raw,er);assert E.check_ef(raw,ef) and not E.check_ef(raw,ef[:-1])
    return len(rec),len(er),len(ef)
# Nodes encode exact residual literal rows. OR proves visible cover,
# children exact restrictions. AND checks occurrence partition and
# pairwise disjoint private scopes. All child IDs strictly smaller.
def add(nodes,F,rule,children=(),terms=()):
    F=tuple(F)
    if rule=='leaf':assert len(private(F))<=1
    elif rule=='or':
        assert len(children)==len(terms)
        for t,j in zip(terms,children):
            assert set(t)<=private(F)
            assert nodes[j][0]==restrict(F,t)
    elif rule=='and':
        assert tuple(c for j in children for c in nodes[j][0])==F
        seen=set()
        for j in children:
            S=private(nodes[j][0]);assert not seen&S;seen|=S
    assert all(j<len(nodes) for j in children)
    nodes.append((F,rule,children,terms));return len(nodes)-1
def eval_dag(nodes,a):
    known=dict(zip(range(4),bits(a,4)));vals=[];visits=0
    for F,rule,children,terms in nodes:
        ans=None
        if rule=='leaf':
            J=sorted(private(F))
            for bs in product((False,True),repeat=len(J)):
                m=dict(zip(J,bs));e=known|m
                if all(any(e[v]==b for v,b in c) for c in F):ans=m;break
        elif rule=='and':
            if all(vals[j] is not None for j in children):
                ans={}
                for j in children:
                    assert not ans.keys()&vals[j].keys();ans.update(vals[j])
        elif rule=='or':
            for j,t in zip(children,terms):
                if vals[j] is not None:
                    assert not vals[j].keys()&t.keys()
                    ans=vals[j]|t
                    for v in private(F):ans.setdefault(v,False)
                    break
        if ans is not None:
            assert set(ans)==private(F)
            e=known|ans;assert all(any(e[v]==b for v,b in c) for c in F)
        vals.append(ans);visits+=1
    return vals[-1],visits

tot=[0,0,0];packets=nodes_count=checks=visits=0
for k in (1,2,3,4):
    legal=tuple(fbd(a) for a in range(16) if a not in (1,3,5,15))
    nodes=[];parts=[add(nodes,legal,'leaf')]
    for i in range(k):
        x,y=4+2*i,5+2*i
        F=tuple(cl([(x,b),(y,b)]+[(j,t) for j in (1,2,3)])
            for b in (False,True) for t in (False,True))
        # when visible, x xor y; cover x or y. Two branches exact.
        terms=({x:True},{y:True});cnt=cover(F,terms)
        tot=[a+b for a,b in zip(tot,cnt)]
        sub=tuple(add(nodes,restrict(F,t),'leaf') for t in terms)
        parts.append(add(nodes,F,'or',sub,terms))
    F=tuple(c for j in parts for c in nodes[j][0]);idx=add(nodes,F,'and',tuple(parts))
    assert idx==len(nodes)-1;raw=N.encode_formula([sorted(c) for c in F])
    for a in (1,3,5,15):
        sat=sum(N.raw_verify(raw,bits(a,4)+w) for w in product((False,True),repeat=2*k))
        checks+=2**(2*k);assert sat==(2**k if a in (1,15) else 4**k)
        if a not in (1,15):continue
        ans,nv=eval_dag(nodes,a);visits+=nv;assert ans is not None
        w=bits(a,4)+tuple(ans[i] for i in range(4,4+2*k));assert N.raw_verify(raw,w)
        code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5);qq,T=N.parse(code,5)
        m=N.Machine(raw,5,qq,lambda s,a,b:T[N.scan_index(s,a,b)]);H=[Q.snap(m)];m.step();H.append(Q.snap(m))
        rec=Q.build(code,raw,H,1,w);assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(qq,T));packets+=1
    nodes_count+=len(nodes);print('k',k,'DAG nodes',len(nodes),'visible multiplicity',2**k,'hidden',4**k)
print('ER records/bits/EF bits',tot,'actual raw Val',checks,'DAG nodes',nodes_count,'evaluation visits',visits,'actual Q',packets)
