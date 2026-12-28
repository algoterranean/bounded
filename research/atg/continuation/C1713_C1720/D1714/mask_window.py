"""Finite actual literal code patterns vs random reveal-mask counting."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("mask1714",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
enc,mark,verify=Q.enc,Q.mark,Q.verify
# Eight genuine distinct SAT raw keys, same namespace, distinct legal
# tautological/unit-sign tags, actual witnesses.
Fs=[]
for x in product((0,1),repeat=3):
    F=enc(tuple(((i,b),) for i,b in enumerate(x)))
    assert verify(F,mark(x));Fs.append(F)
assert len(set(Fs))==8
# Four representative physically total literal deterministic codes.
patterns=[];sizes=[];runs=0
for rule in (lambda j:False,lambda j:True,lambda j:j%2==0,lambda j:j<4):
    E,run,q=Q.literal_lookup(tuple((F,int(rule(j))) for j,F in enumerate(Fs)))
    pat=tuple(int(run(F)[0]) for F in Fs);runs+=len(Fs);patterns.append(pat);sizes.append(len(E))
def distance(a,b):return sum(x!=y for x,y in zip(a,b))
# Negative mask 1=unrevealed. Existence of count-separated mask in this
# tiny menu, independent of whether model actually contains such secrets.
mask=next(a for a in product((0,1),repeat=8) if all(distance(a,p)>=2 for p in patterns))
assert min(distance(mask,p) for p in patterns)>=2
# Relevance: if all hidden accepted ambient, mismatches can only be
# ambient accepts on revealed positive rows. Model omission necessary.
controls=0
for p in product((0,1),repeat=8):
    if all(not h or a for h,a in zip(mask,p)):
        assert sum(h!=a for h,a in zip(mask,p))==sum(not h and a for h,a in zip(mask,p))
        controls+=1
# Exact binomial probability bound via E[2^-D]=(3/4)^N:
# 2^(N/4)*(3/4)^N < (9/10)^N for N divisible by4.
balls=0
for N in (4,8,12,16):
    from math import comb
    mass=sum(comb(N,j) for j in range(N//4+1))
    assert mass*10**N <= 2**N*9**N
    balls+=1
print(dict(native_code_bits=sizes,actual_runs=runs,raw_positive_keys=len(Fs),
           menu_patterns=len(patterns),separated_mask=mask,
           min_menu_distance=min(distance(mask,p) for p in patterns),
           all_hidden_accepted_controls=controls,ball_checks=balls))
