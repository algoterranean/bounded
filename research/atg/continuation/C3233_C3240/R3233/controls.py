"""Finite exact native raw/Val controls for the compressed bit claim carrier.
Restricted concrete template verifier, NOT a realization of E^NP ⊆ NE.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw

def generate(e,n):
    # e0 and e1 produce distinct contradictory literal raw words;
    # e2 is satisfiable, tests the independent negative guard.
    w=1+n%4
    core=[[(0,True)],[(0,e==2)]]
    if e==1: core.reverse()
    return mark(N.encode_formula(core+[
        [(i,True),(i,False)] for i in range(1,w)
    ]))

def check_claim(e,n,ell,tag,i,b,record):
    # A paid local replay of the actual restricted generator and two
    # opposite raw unit clauses. This is the explicit fixture proof branch.
    if e not in (0,1,2) or n<1 or ell<1 or ell>30:return False
    F=generate(e,n)
    if len(F)>2**ell or tuple(record)!=tuple(F):return False
    f=unmark(record)
    if f is None:return False
    try:w,C=parse_raw(f)
    except ValueError:return False
    if not any(((v,not a),) in C for c in C if len(c)==1 for v,a in c):return False
    if tag==0:return i==len(record) and b==0
    if tag==1:return 0<=i<len(record) and b==record[i]
    return False

def pack(e,n,ell,F):
    return [(0,len(F),0,tuple(F))]+[(1,i,b,tuple(F)) for i,b in enumerate(F)]

def check(e,n,ell,F,records):
    if len(records)!=len(F)+1:return False
    for j,(tag,i,b,r) in enumerate(records):
        if (tag,i,b)!=((0,len(F),0)if j==0 else (1,j-1,F[j-1])):return False
        if not check_claim(e,n,ell,tag,i,b,r):return False
    return True

cases=claims=vals=rejects=0
for e,n in product((0,1,2),range(1,17)):
    F=generate(e,n);ell=len(F).bit_length();p=pack(e,n,ell,F)
    assert check(e,n,ell,F,p)==(e!=2)
    if e==2:
        rejects+=1
        continue
    w,_=parse_raw(unmark(F))
    assert all(not val(F,mark(a)) for a in product((0,1),repeat=w))
    cases+=1;claims+=len(p);vals+=2**w
    assert not check(e,n,ell,F,p[:-1])
    assert not check(e,n,1,F,p)
    wrong=list(p);tag,i,b,r=wrong[0];wrong[0]=(tag,i+1,b,r)
    assert not check(e,n,ell,F,wrong)
    wrong=list(p);tag,i,b,r=wrong[-1];wrong[-1]=(tag,i,1-b,r)
    assert not check(e,n,ell,F,wrong)
    wrong=list(p);tag,i,b,r=wrong[-1];wrong[-1]=(tag,i,b,r[:-1])
    assert not check(e,n,ell,F,wrong)
    rejects+=5
print("actual compressed-claim template packs",cases,"literal length/bit receipts",claims,"native Val negatives",vals,"record/guard mutations rejected",rejects)
