"""Toy actual ER-certificate syntactic checker, Cook family and log-search schedule.
NOT a PA checker, no physical elapsed claim for Python loop counts.
"""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3273_C3280/A3278'))
from seed import raw as er_raw,State,encode_proof,check_er_native
sys.path.insert(0,str(D/'C3241_C3248/G3244'))
from source3244 import raw,N,real_reply,carrier
F=er_raw([[1],[-1]]);P=State(F);i=P.emit(('s',0,1,1,frozenset()))
proof=encode_proof(P.records,i);assert check_er_native(F,proof)
bad=proof[:-1];assert not check_er_native(F,bad)
# Tiny fixed checker: self-delimited two-bit token addresses an actual proof
# word; toy consistency fixture all malformed, inconsistency fixture one valid.
def accepted(token,good):
    table=(bad,bad,proof if good else bad,bad)
    return check_er_native(F,table[token])
def cook(N0,good):
    # N0 physical witness variables, first two are token bits (padded zeros if short).
    # Exact truth-table clauses for the actual checked constant-size token predicate.
    C=[]
    k=min(2,N0)
    for b in product((0,1),repeat=k):
        v=sum(x<<i for i,x in enumerate(b))
        if not accepted(v,good):C.append(tuple((i,1-x)for i,x in enumerate(b)))
    # Every physical witness variable occurs; literal taut tags.
    C += [((i,0),(i,1))for i in range(N0)]
    return raw(C)
def recognize(f,good):
    return next((n for n in range(1,len(f)+1)if cook(n,good)==f),None)
# Real decoder check enumeration of token lengths ≤floor log2 n.
def solve(f,good):
    n=recognize(f,good);assert n is not None
    calls=0
    if n>=2:
        budget=max(0,n.bit_length()-1)
        for k in range(min(2,budget)+1):
            # Fixed decoder treats zero-extension as padded proof token.
            # To preserve threshold illustration require physical length 2.
            for token in range(1<<k):
                calls+=1
                if k==2 and accepted(token,good):
                    a=tuple((token>>i)&1 for i in range(2))+(0,)*(n-2)
                    assert N.raw_verify(f,a)
                    return a,calls,0
    full=0
    for a in product((0,1),repeat=n):
        full+=1
        if N.raw_verify(f,a):return a,calls,full
    return None,calls,full
qcalls=fast=slow=vals=checks=0
for good in (False,True):
    for n in range(1,9):
        f=cook(n,good)
        for a in product((0,1),repeat=n):
            token=sum(a[i]<<i for i in range(min(2,n)))
            assert bool(N.raw_verify(f,a))==accepted(token,good);vals+=1
        a,k,t=solve(f,good);checks+=k
        want=good and n>=2
        assert bool(a is not None)==want
        if not want:assert t==2**n;slow+=1
        if n>=4 and good:assert t==0;fast+=1
        if a is not None:
            E,ep=carrier((0,1),(1,0));_,ok=real_reply(E,ep,1,f,a);assert ok;qcalls+=1
print('actual toy ER proof bits',len(proof),'checked raw truth assignments',vals,
      'schedule checker calls',checks,'fast/unsat exhaustive',fast,slow,'actual YES Q',qcalls,flush=True)
