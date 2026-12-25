#!/usr/bin/env python3
"""E769 finite speculative-read controls; no simulation of KPT extraction."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
ALPHABET=("0","1","#")
class Budget(Exception): pass

def solve_virtual(F, transducer, known, limit, steps):
    # No guessed slot payload is returned, only an independently verified answer.
    counts=[0,0,0]
    for vector in product(ALPHABET,repeat=limit):
        seen={}; used=0
        def read(slot,j):
            nonlocal used
            counts[0]+=1
            if counts[0] > 10**9: raise RuntimeError("global control runaway")
            if slot in known:
                return known[slot][j] if j<len(known[slot]) else "#"
            key=(slot,j)
            if key in seen:
                counts[1]+=1
                return seen[key]
            if used>=limit: raise Budget()
            seen[key]=vector[used]; used+=1
            return seen[key]
        n_steps=0
        def tick():
            nonlocal n_steps
            n_steps+=1
            if n_steps>steps: raise Budget()
        try:
            a=transducer(read,tick)
        except Budget:
            counts[2]+=1
            continue
        if V(F,a): return a,counts
    return None,counts

def eval_actual(transducer,words,known):
    reads=set(); n=0
    def read(slot,j):
        if slot not in known: reads.add((slot,j))
        w=words[slot]
        return w[j] if j<len(w) else "#"
    def tick():
        nonlocal n
        n+=1
    return transducer(read,tick),len(reads),n

def transducer(read,tick):
    # Ordinary finite deterministic bit/EOF queries with repeated coordinate,
    # known earlier-slot data, and access to a distinct unknown virtual slot.
    def rd(slot,j):
        tick()
        return read(slot,j)
    x=rd(1,0)
    assert rd(1,0)==x
    r=rd(0,1)                # known earlier slot, never a guessed read
    j=1 if x=="1" else 0
    y=rd(2,j)
    z=rd(1,2)
    w=rd(2,4)                # EOF can be a genuinely relevant symbol
    return ("1" if x=="1" else "0")+("1" if y=="1" else "0")+("1" if z==w==r else "0")

F=cnf([[1],[-2],[3]])
known={0:"0"}              # actual read at index 1 is EOF
actual={0:"0",1:"1",2:"10"}
a,reads,steps=eval_actual(transducer,actual,known)
assert a=="101" and V(F,a) and reads==4 and steps==6
got,cnt=solve_virtual(F,transducer,known,4,6)
assert got=="101" and cnt[1]>0
assert solve_virtual(F,transducer,known,3,6)[0] is None
assert solve_virtual(F,transducer,known,4,5)[0] is None
# Check every real finite virtual-input word pair up to three bits, all possible
# conjunctions of three unit constraints, and the exact coverage implication.
words=["".join(w) for n in range(4) for w in product("01",repeat=n)]
controls=cover=0
solved={}
for target in product("01",repeat=3):
    raw=cnf([[i+1 if b=="1" else -(i+1)] for i,b in enumerate(target)])
    got,cnt=solve_virtual(raw,transducer,known,4,6)
    if got is not None: assert V(raw,got)
    solved[target]=got
    for u,v in product(words,repeat=2):
        out,r,t=eval_actual(transducer,{0:"0",1:u,2:v},known)
        controls+=1
        if V(raw,out) and r<=4 and t<=6:
            cover+=1
            assert got is not None and V(raw,got)
# Contradictory CNF cannot yield an actual verifying witness on any guessed field.
assert solve_virtual(cnf([[1],[-1]]),transducer,known,4,6)[0] is None
print("E769 finite speculation controls",controls,"actual word-pair/formula comparisons;",
      cover,"coverage implications; repeated-coordinate consistency, unknown-read cutoff,",
      "step cutoff and no false positive on UNSAT PASS")
