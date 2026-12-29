"""Pinned raw-CNF tautology metadata and genuine five-tape wildcard scan locality.
Fixed literal core fixture, not a general compact self-loader emitter.
"""
from pathlib import Path
from itertools import product
import sys,importlib.util
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N

def suffix(bits):return tuple(((0,1),(0,0),(0,b)) for b in bits)
def alias(core,bits):return P.encode(tuple(core)+suffix(bits))

def compile_pattern(template,free):
    # State 0 expects true left wall. State i+1 checks raw bit i; last checks EOF.
    # At wildcard bit both scan symbols 1 and 2 have identical physical action/dest.
    n=len(template);q=n+2
    def row(s,a,w):
        def R(dst,im):return N.Row(dst,w+(im,)+(1,)*5)
        if s==0:return R(1,2) if a==0 else R(q+1,1)
        if s==n+1:return R(q,1) if a==3 else R(q+1,1)
        j=s-1;good=a in (1,2) if j in free else a==template[j]+1
        return R(s+1,2) if good else R(q+1,1)
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    return rows,q

def snap(M):return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes)
def trace(F,rows,q):
    M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    snaps=[snap(M)];actions=[];addrs=[]
    while M.s<q:
        a=N.read_input(M.F,M.h);w=tuple(t.get(h,0) for t,h in zip(M.tapes,M.head));j=N.scan_index(M.s,a,w)
        addrs.append(j);actions.append(rows[j]);M.step();snaps.append(snap(M))
    return tuple(snaps),tuple(actions),tuple(addrs)

cases=assignments=steps=address_changes=rejects=0
for core,m in [((((0,1),),),2),((((0,1),(1,0)),((1,1),)),3)]:
    C=P.encode(core);n=P.width(P.parse(C))
    F0=alias(core,(0,)*m);F1=alias(core,(1,)*m)
    free=frozenset(i for i,(a,b) in enumerate(zip(F0[:-1],F1[:-1])) if a!=b)
    assert len(free)==m and len(F0)==len(F1)
    # Every wildcard is a sign token's final bit (010↔011), not a name or variable width bit.
    assert all(i%3==2 and F0[i-2:i]==(0,1) for i in free)
    rows,q=compile_pattern(F0[:-1],free);base=trace(F0,rows,q)
    for bits in product((0,1),repeat=m):
        F=alias(core,bits);assert P.width(P.parse(F))==n
        t=trace(F,rows,q);assert t[0][-1][1]==q
        assert t[0]==base[0] and t[1]==base[1]
        # Local table-row identifiers may differ because scanned input symbol differs;
        # configuration/action histories identical, but full trace must reframe row IDs if stored.
        diff=sum(a!=b for a,b in zip(t[2],base[2]));assert diff==sum(bits)
        address_changes+=diff;steps+=len(t[1]);cases+=1
        for a in product((0,1),repeat=n):
            w=P.mark(a);assert P.verify(C,w)==P.verify(F,w);assignments+=1
    fixed=next(i for i in range(len(F0)-1) if i not in free)
    bad=tuple((1-b if i==fixed else b) for i,b in enumerate(F0))
    assert trace(bad,rows,q)[0][-1][1]==q+1;rejects+=1
    # Flip fixed polarity of one of the first two tautology anchors: valid wildcard template rejected.
    j=len(C)-1+2 # after clause opener token? choose actual fixed sign token by scanning suffix below instead
    anchor=next(i for i in range(len(C)-1,len(F0)-1) if i%3==2 and i not in free and F0[i-2:i]==(0,1))
    bad2=tuple((1-b if i==anchor else b) for i,b in enumerate(F0))
    assert trace(bad2,rows,q)[0][-1][1]==q+1;rejects+=1
# Semantic code dependence not eliminated: same assignment cannot satisfy x and not x.
X=P.encode((((0,1),),));NX=P.encode((((0,0),),))
assert not any(P.verify(X,P.mark(a)) and P.verify(NX,P.mark(a)) for a in product((0,1),repeat=1))
print(f'actual native alias runs={cases}; equal physical action/configuration rows={steps}; literal scanned row-ID changes={address_changes}; marked Val equivalences={assignments}; fixed-template rejects={rejects}; semantic obstruction=1')
