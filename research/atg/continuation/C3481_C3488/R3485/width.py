"""Actual historical raw-CNF bounded-width certificate/greedy solver.
Uses existing native ER record codec; not an all-model compiled machine."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3473_C3480/R3477'))
from producer import *

def clean(C):
    return all(-p not in C for p in C)

def width_refute(f,w):
    """Return actual occurrence-indexed resolution proof or None.
    Every retained non-tautological clause has size<=w."""
    db=ProofDB(f);seen={};todo=[];pairs=0
    for i,C in enumerate(db.db):
        if len(C)<=w and clean(C) and C not in seen:
            seen[C]=i;todo.append(C)
    if frozenset() in seen:return db.encoded(seen[frozenset()]),pairs,len(db.recs)
    at=0
    while at<len(todo):
        A=todo[at]
        for B in todo[:at]:
            for p in sorted(A):
                if -p not in B:continue
                pairs+=1
                C=(A-{p})|(B-{-p})
                if len(C)>w or not clean(C) or C in seen:continue
                i=db.res(seen[A],seen[B],p);seen[C]=i;todo.append(C)
                if not C:return db.encoded(i),pairs,len(db.recs)
        at+=1
    return None,pairs,len(db.recs)

def restrict(f,assignment):
    return [frozenset(p for p in C if abs(p)not in assignment) for C in f
            if not any(abs(p)in assignment and assignment[abs(p)]==(p>0) for p in C)]

def raw_of(f):
    return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in sorted(c))for c in f]))

def stage(raw,w):
    f=parse_raw(raw);W=width(f)
    p,trials,lines=width_refute(f,w);failed=0
    if p is not None:
        assert check_er_native(raw,p)
        return bytes([0])+p,trials,lines,failed
    chosen={}
    for i in range(1,W+1):
        z=restrict(f,{**chosen,i:False})
        p,T,L=width_refute(z,w);trials+=T;lines+=L
        if p is not None:
            assert check_er_native(raw_of(z),p)
            chosen[i]=True;failed+=1
        else:chosen[i]=False
    candidate=bytes([int(chosen[i])for i in range(1,W+1)]+[1])
    if N.raw_verify(raw[:-1],candidate[:-1]):return bytes([1])+candidate,trials,lines,failed
    return None,trials,lines,failed

def signed(raw):
    f=parse_raw(raw);T=L=B=0
    for w in range(width(f)+1):
        ans,t,l,b=stage(raw,w);T+=t;L+=l;B+=b
        if ans is not None:return ans,w,T,L,B
    raise AssertionError("full resolution complete")
