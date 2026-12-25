#!/usr/bin/env python3
"""E787 finite indexed Boolean-witness enumeration using actual native dense V."""
from pathlib import Path
import random,sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def circuits(k,s):
    # input truth tables + constants, then topologically appended gates
    base=[tuple((i>>j)&1 for i in range(1<<k)) for j in range(k)]
    base += [tuple(0 for _ in range(1<<k)),tuple(1 for _ in range(1<<k))]
    def rec(w,num):
        yield from w
        if not num:return
        for aa in w:
            yield from rec(w+[tuple(1-v for v in aa)],num-1)
        for aa in w:
            for bb in w:
                yield from rec(w+[tuple(a&b for a,b in zip(aa,bb))],num-1)
                yield from rec(w+[tuple(a|b for a,b in zip(aa,bb))],num-1)
    yield from rec(base,s)

def witness_set(t,s):
    if t==0:return {''}
    k=(t-1).bit_length()
    return {''.join(map(str,a[:t])) for a in circuits(k,s)}

def control():
    rng=random.Random(787);sets={};total=0;yes=0;small_sat=0
    for t in range(1,9):
        old=set()
        for s in range(3):
            w=witness_set(t,s);assert old<=w;old=w;sets[t,s]=w;total+=len(w)
            for a in w:assert len(a)==t and set(a)<=set('01')
    for _ in range(240):
        t=rng.randrange(1,9);cs=[[rng.choice((-1,1))*rng.randrange(1,t+1) for _ in range(rng.randrange(1,5))] for _ in range(rng.randrange(2,8))]
        cs.append([t,-t]);F=cnf(cs);s=rng.randrange(3)
        h=next((a for a in sets[t,s] if V(F,a)),None)
        if h is not None:yes+=1;assert V(F,h)
        st=any(V(F,''.join(a)) for a in product('01',repeat=t))
        small_sat+=st
        if h is not None:assert st
        # Independently, enforce a specified dense assignment by native unit clauses.
        a=''.join(rng.choice('01') for _ in range(t));G=cnf([[j+1 if bit=='1' else -j-1] for j,bit in enumerate(a)])
        assert V(G,a) and ((a in sets[t,s])==any(V(G,b) for b in sets[t,s]))
    # parity on 3 index bits uses >1 AND/OR/NOT gate, but constants use 0.
    parity=''.join(str(i.bit_count()&1) for i in range(8));F=cnf([[j+1 if v=='1' else -j-1] for j,v in enumerate(parity)])
    assert parity not in sets[8,1] and V(F,parity)
    assert '11111111' in sets[8,0]
    assert V('','') and witness_set(0,0)=={''}
    print(f'E787 240 native random formula and 240 unique-witness controls; {yes} bounded-circuit YES vs {small_sat} actual SAT; {total} distinct enumerated indexed assignments; parity one-gate absent and constant zero-gate PASS')
if __name__=='__main__':control()
