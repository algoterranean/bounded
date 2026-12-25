#!/usr/bin/env python3
"""E777 finite permanent speculative-ledger / Boolean observer controls.
Virtual projection fixtures only: no claimed KPT extraction or actual H bytes.
"""
from itertools import product
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V

KEYS=[cnf([[s*v]]) for v in range(1,9) for s in (1,-1)]
def witness(key):
    j=KEYS.index(key); n=j//2+1
    return "0"*(n-1)+("1" if j%2==0 else "0")
def invalid(key):
    a=witness(key);return a[:-1]+str(1-int(a[-1]))
def project(F,ledger):
    return (F,1,ledger[F]) if F in ledger else (F,0,"")

def fixture(i,prefix,b):
    # Actual native key F_A initially invalid; a virtual middle bit
    # distinguishes possible B/C; a later candidate upgrades A.
    A,B,C=KEYS[:3]
    if i==0:return A,invalid(A)
    if i==1:
        key=B if b==0 else C
        return key,witness(key)
    act=prefix[1][1]==1
    return A,witness(A) if act else invalid(A)

def closure(q,term):
    ledger={};passes=0;nodes=set()
    def step(i,prefix):
        if i==q:return False
        for b in (0,1):
            F,a=term(i,prefix,b)
            nodes.add((prefix,b,F,a))
            if V(F,a) and F not in ledger:
                ledger[F]=a
                return True
            if step(i+1,prefix+(project(F,ledger),)):
                return True
        return False
    # In each pass, an actual restart happens only on permanent new key.
    while True:
        passes+=1
        if not step(0,()):break
        assert passes<=len(KEYS)+1
    assert passes==len(ledger)+1
    # Enumerate all virtual observation paths under the final unchanged ledger.
    paths=0
    def verify(i,prefix):
        nonlocal paths
        if i==q:
            paths+=1;return
        for b in (0,1):
            F,a=term(i,prefix,b)
            if V(F,a): assert F in ledger and V(F,ledger[F])
            verify(i+1,prefix+(project(F,ledger),))
    verify(0,())
    return ledger,passes,len(nodes),paths

d,p,n,s=closure(3,fixture)
assert set(d)==set(KEYS[:3]) and p==4 and s==8
fixture_stats=(p,n,s)

rng=Random(777);passes_total=nodes_total=paths_total=0
for _ in range(250):
    q=5
    salt=[rng.randrange(1000) for i in range(q)]
    # Deterministic term output depends only on previously observed
    # projections plus actual hypothetical observation b, not directly on ledger.
    def term(i,prefix,b):
        z=salt[i]+11*b+sum((j+1)*(KEYS.index(F)+3*yes+sum(map(int,w)))
                              for j,(F,yes,w) in enumerate(prefix))
        F=KEYS[z%len(KEYS)]
        return F,witness(F) if (z//len(KEYS))%3 else invalid(F)
    d,p,n,s=closure(q,term)
    passes_total+=p;nodes_total+=n;paths_total+=s

# Finite Boolean relation powerhouse: exact reachable states of arbitrary
# unknown-symbol prefix, followed by genuine known frozen-token repeats.
def compose(A,B):
    # A and B represented by per-source reachable target sets.
    return [set().union(*(B[j] for j in A[i])) for i in range(len(A))]
def power(A,m):
    n=len(A); P=[{i} for i in range(n)]
    while m:
        if m&1:P=compose(P,A)
        A=compose(A,A);m>>=1
    return P
def reachable(delta,w,m,frozen,s):
    R=[{row[0],row[1]} for row in delta]
    Q=[{row[frozen]} for row in delta]
    return compose(power(R,m),power(Q,w))[s]

controls=0
for _ in range(250):
    n=rng.randint(1,9)
    delta=[[rng.randrange(n),rng.randrange(n)] for i in range(n)]
    s=rng.randrange(n);m=rng.randrange(9);w=rng.randrange(12);f=rng.randrange(2)
    got=reachable(delta,w,m,f,s)
    expect=set()
    for stream in product((0,1),repeat=m):
        y=s
        for b in stream:y=delta[y][b]
        for _ in range(w):y=delta[y][f]
        expect.add(y)
    assert got==expect;controls+=1
# Parity automaton has all outcomes over even or odd *huge* unknown prefix.
delta=[[0,1],[1,0]]; B=(1<<256)
assert reachable(delta,B//2+1,B//2,0,0)=={0,1}
assert reachable(delta,B//2+1,0,1,0)=={1}
print("E777 permanent closure fixtures 251;",passes_total+fixture_stats[0],"passes;",nodes_total+fixture_stats[1],"exploration nodes;",paths_total+fixture_stats[2],"stable observation paths;",
      controls,"Boolean relation checks plus 257-bit horizon parity PASS")
