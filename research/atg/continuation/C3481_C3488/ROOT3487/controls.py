"""Real mixed-answer source and wrapper control for greedy packet/receipt.
The source is a finite trie for the explicitly tested YES queries,
not a general SAT solver claim. No host SAT oracle is used during
actual machine execution; exhaustive validation checks each reached query.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I

def trie_source(yes_queries):
    states=[{}];accept=set()
    for b in yes_queries:
        st=0
        for x in b:
            if x not in states[st]:
                states[st][x]=len(states);states.append({})
            st=states[st][x]
        accept.add(st)
    sink=len(states);states.append({});q=len(states)
    def row(s,a,w):
        if a==0: dst=s;move=2
        elif a==3: dst=q if s in accept else q+1;move=1
        else:dst=states[s].get(a-1,sink);move=2
        return N.Row(dst,tuple(w)+(move,)+(1,)*5)
    return q,N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)

def assignments(F,m):
    return [v for v in product((0,1),repeat=m) if N.raw_verify(F,v)]
def read_query(M,m):
    p=m+2;bits=[]
    while M.tapes[1].get(p,0)!=2:
        bits.append(M.tapes[1].get(p,0));p+=1
    return tuple(bits)

runs=queries=yes=no=boundaries=valuations=steps=0
for desired in ((1,0),(0,1)):
    m=len(desired)
    F=N.encode_formula([[(j,bool(v))] for j,v in enumerate(desired)])
    orig=assignments(F,m);assert orig==[desired]
    true_queries=set();U=F
    for j,bit in enumerate(desired):
        U0=U+N.encode_formula([[(j,False)]])
        if assignments(U0,m):true_queries.add(U0)
        U+=N.encode_formula([[(j,bool(bit))]])
    q,E=trie_source(true_queries)
    source=I.IndexedKernel(E);source.START=I.START;T=Rect(source,I);row=lru_cache(None)(T.decode_literal)
    M=N.Machine(F,2,T.q,row);prev=0
    # generous single bound accounting for full physical source core:
    # every tested call's actual macro time is measured independently.
    local_budget=1000000
    while M.s<T.q:
        if M.s==13:
            U=read_query(M,m);r=len(M.out)
            expected=F+tuple(b for j,x in enumerate(M.out)for b in N.encode_formula([[(j,bool(x))]]))
            assert U==expected and len(U)<=len(F)+r*(3*m+12)
            assert tuple(M.out)==desired[:r]
            for a in product((0,1),repeat=m):
                assert N.raw_verify(U,a)==(N.raw_verify(F,a) and tuple(a[:r])==tuple(M.out))
                valuations+=1
            assert M.t<=local_budget*(r+1)
            prev=r;boundaries+=1
        if M.s==67:
            U0=read_query(M,m);assert U0[-1]==1
            truth=bool(assignments(U0,m));assert truth==(U0 in true_queries)
            queries+=1;yes+=int(truth);no+=int(not truth)
        M.step()
        assert M.t<=local_budget*(m+1)
    assert M.s==T.q and tuple(M.out)==desired and N.raw_verify(F,tuple(M.out))
    runs+=1;steps+=M.t
print('actual full mixed-source native runs',runs,'physical query calls',queries,'true',yes,'false',no,
      'actual greedy packet rows',boundaries,'exhaustive prefix valuations',valuations,'full physical transitions',steps)
