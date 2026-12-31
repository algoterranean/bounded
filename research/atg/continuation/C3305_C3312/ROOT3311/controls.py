"""Literal finite unary-DFA controls and actual marked ER certificate fixture.
ER proves an explicitly contradictory propositional premise, NOT PA inconsistency.
"""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3273_C3280/A3278'))
from seed import raw,State,encode_proof,check_er_native
F=raw([[1],[-1]])
P=State(F); i=P.emit(('s',0,1,1,frozenset()))
proof=encode_proof(P.records,i)
assert check_er_native(F,proof)
bad=proof[:-1]
assert not check_er_native(F,bad)

def threshold(a,k):
    assert 0<=a<k
    return (0,tuple(min(q+1,a) if q<=a else q for q in range(k)),
            tuple(q==a for q in range(k)))
def empty(k):
    return (0,tuple(range(k)),(False,)*k)
def run(d,n):
    q,step,yes=d
    for _ in range(n): q=step[q]
    return yes[q]
def equal(d,e):
    q,s,y=d; r,t,z=e
    seen=set()
    while (q,r) not in seen:
        seen.add((q,r))
        if y[q]!=z[r]: return False
        q,r=s[q],t[r]
    return True
def all_dfa(k):
    for q in range(k):
        for s in product(range(k),repeat=k):
            for y in product((False,True),repeat=k):
                yield(q,s,y)

# Exhaust all literal state tables up through four states. Product-walk
# equality decides all unary lengths, not just a testing prefix.
count=0;good=0
for k in range(1,5):
    menu=list(all_dfa(k))
    for a in range(0,7):
        target=threshold(a,a+1)
        g=sum(equal(d,target) for d in menu)
        assert bool(g)==(a+1<=k)
        count+=len(menu);good+=g
    g=sum(equal(d,empty(1))for d in menu)
    assert g>0
    count+=len(menu);good+=g
print('all-length unary DFA table comparisons',count,'matching tables',good)

# Actual checked proof-carrier menu, monotone length-closed. This tests
# exact automaton budget at a real finite marked proof length.
for menu in ((bad,), (bad,proof)):
    vals=[len(w)for w in menu if check_er_native(F,w)]
    a=min(vals)if vals else None
    matches=0
    for k in range(1,33):
        condition=a is None or a<=k-1
        if condition:
            d=empty(k)if a is None else threshold(a,k)
            for n in range(48):
                B=any(len(w)<=n and check_er_native(F,w) for w in menu)
                assert B==run(d,n);matches+=1
        else:
            # every pair of prefixes 0..a separated by suffix a-j
            assert a is not None and k<a+1
            for i,j in ((i,j)for i in range(a+1)for j in range(i+1,a+1)):
                assert not run(threshold(a,a+1),i+a-j)
                assert run(threshold(a,a+1),j+a-j)
    print('native ER menu first proof bits',a,'accepted-budget comparisons',matches)
