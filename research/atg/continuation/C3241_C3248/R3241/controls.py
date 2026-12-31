"""Finite structural controls using actual native raw Val.
Exhaustive tiny nondet branches and max counts; does not implement collapse."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw

def raw(C):return mark(N.encode_formula(C))
def u(b):return [(0,bool(b))]
def form(b,k):
    return raw([u(1),u(b)]+[[(i,True),(i,False)] for i in range(1,k)])
def witness(F):
    w,_=parse_raw(unmark(F))
    return next((mark(a) for a in product((0,1),repeat=w) if val(F,mark(a))),None)
def roster(t,s):
    a,b,c=t
    return [form((a^b^k^s)&1,1+(c+k)%3) for k in range(4+s)] + [form(a,1),form(b,2)]
def valid_pack(F,P):
    return len(F)==len(P) and all(w is None or val(f,w) for f,w in zip(F,P))
def packs(F):
    W=[witness(f) for f in F]
    for mask in product((0,1),repeat=len(F)):
        if any(b and w is None for b,w in zip(mask,W)):continue
        P=tuple(w if b else None for b,w in zip(mask,W));assert valid_pack(F,P)
        yield P
def count(P):return sum(w is not None for w in P)
def stage(T,s):
    options=[(t,old,P) for t,old in T for P in packs(roster(t,s))]
    mx=max(count(P) for t,old,P in options)
    keep=[(t,old+(P,)) for t,old,P in options if count(P)==mx]
    for t,old in keep:
        for j,P in enumerate(old):
            F=roster(t,j)
            assert valid_pack(F,P)
            assert all((w is not None)==(witness(f) is not None) for f,w in zip(F,P))
    return keep,mx,len(options)
# A concrete tiny compressed generator: accepted branch outputs are indexed
# by short parameters; explicit no-SAT table is sound for these tiny branches.
def receipt_check(T,s,ix,F,C):
    if not T or not (0<=ix<len(T)):return False
    outputs=[roster(t,s)[-1]for t,old in T]
    if tuple(F)!=tuple(outputs[ix]) or len(C)!=len(outputs):return False
    for f,records in zip(outputs,C):
        w,_=parse_raw(unmark(f))
        if len(records)!=2**w:return False
        for aa,r in zip(product((0,1),repeat=w),records):
            if r!=mark(aa) or val(f,r):return False
    return True
T=[(t,()) for t in product((0,1),repeat=3)]
total=checks=0;maxes=[]
for s in range(2):
    T,m,q=stage(T,s);maxes.append(m);total+=q
    checks+=sum(len(P) for t,old in T for P in old)
# For the sign case use every retained branch's guaranteed contradiction.
# Keep the old actual tuples; form one additional fixed generator output.
outs=[form(0,1+t[2])for t,old in T]
def cert(outs):
    return [tuple(mark(a)for a in product((0,1),repeat=parse_raw(unmark(f))[0]))for f in outs]
C=cert(outs)
accepted=rejects=0
for ix,F in enumerate(outs):
    # use the same certificate format and separately verify literal branch
    # output equality and exhaustive actual false Val for every branch.
    def check(j,word,C):
        if not (0<=j<len(outs)) or tuple(word)!=tuple(outs[j]) or len(C)!=len(outs):return False
        for f,rs in zip(outs,C):
            w,_=parse_raw(unmark(f))
            if tuple(rs)!=tuple(mark(a)for a in product((0,1),repeat=w)):return False
            if any(val(f,r)for r in rs):return False
        return True
    assert check(ix,F,C);accepted+=1
    assert not check(ix,F[:-1],C)
    assert not check(ix,F,C[:-1]);rejects+=2
print("actual nondet max pack branches",total,"stage maxima",maxes,"retained branches",len(T),"old row exactness checks",checks)
print("actual finite compressed universal-negative receipts",accepted,"mutations rejected",rejects)
