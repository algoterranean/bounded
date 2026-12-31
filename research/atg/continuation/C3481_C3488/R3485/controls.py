from width import *
from random import Random
rng=Random(3485)
cases=positives=negatives=stages=pairs=records=flips=0
def check(f):
    global cases,positives,negatives,stages,pairs,records,flips
    raw=raw_of(f);F=parse_raw(raw)
    sat=any(all(any(bool(x>>(abs(p)-1)&1)==(p>0) for p in C)for C in F)for x in range(1<<width(F)))
    P,w,T,L,B=signed(raw);assert bool(P[0])==sat
    if sat:assert N.raw_verify(raw[:-1],P[1:-1]);positives+=1
    else:assert check_er_native(raw,P[1:]);assert not check_er_native(raw,P[1:-1]);negatives+=1
    cases+=1;stages+=w+1;pairs+=T;records+=L;flips+=B
    return P,w
for j in range(220):
    m=rng.randrange(1,6)
    f=[tuple((1 if rng.randrange(2)else -1)*(rng.randrange(m)+1)for _ in range(rng.randrange(5)))for _ in range(rng.randrange(9))]
    check(f)
print("actual random cases",cases,"positive",positives,"negative",negatives,"width stages",stages,"resolution pairs",pairs,"records",records,"proved prefix flips",flips)
# SAT odd-parity triples: not renamable Horn, each has complete positive
# conflict triangle and at least 2 deletions; each local lex zero child at
# a forced final bit immediately has empty clause. These can be linked
# by extra equalities on triples if desired; no incidence-width assertion.
def parity3(i,parity):
    ns=[3*i+j for j in (1,2,3)]
    return [tuple(-p if b else p for p,b in zip(ns,x)) for x in product((False,True),repeat=3)if sum(x)%2!=parity]
big=0
for t in (2,4,8,16):
    F=[C for i in range(t) for C in parity3(i,1)]
    raw=raw_of(F);f=parse_raw(raw)
    assert renaming(f) is None
    assert all((3*i+a,3*i+b) in conflict_edges(f)for i in range(t)for a,b in [(1,2),(1,3),(2,3)])
    P,w,T,L,B=signed(raw)
    assert P[0] and w==0 and B==t and N.raw_verify(raw[:-1],P[1:-1])
    F+=parity3(t-1,0);raw=raw_of(F)
    P,w,T,L,B=signed(raw)
    assert not P[0] and w==3 and check_er_native(raw,P[1:])
    assert not check_er_native(raw_of(F[:-4]),P[1:])
    if t==8:
        Path(__file__).with_name("sample.raw.bits").write_bytes(raw);Path(__file__).with_name("sample.er.bits").write_bytes(P[1:])
    big+=2
print("actual odd-parity fixtures",big,"SAT profile 0, UNSAT profile 3, deletion-Horn lower",32)
# A deliberately misleading low width stage: negative zero-child is
# inconsistent but only width >=2 can certify it; greedy wrong branch
# does not produce a wrong signed packet.
f=[(1,a,b)for a,b in product((2,-2),(3,-3))]
raw=raw_of(f)
assert stage(raw,0)[0] is None
P,w,*_=signed(raw);assert P[0] and w==2 and N.raw_verify(raw[:-1],P[1:-1])
print("actual failed narrow stage rejected; width2 recovers valid witness")
# Low lex width is compatible with a large connected primal/incidence
# graph: positive binary clauses on z_i,z_j form a subdivision of K_t
# in incidence and a clique in primal. Every base lex witness satisfies
# all those extra clauses, and failed prefix zeros still contain empty.
dense=0
for t in (4,8,12):
    F=[C for i in range(t)for C in parity3(i,1)]+list(combinations(range(3,3*t+1,3),2))
    raw=raw_of(F);P,w,T,L,B=signed(raw)
    assert P[0] and w==0 and B==t and N.raw_verify(raw[:-1],P[1:-1])
    F+=parity3(t-1,0);raw=raw_of(F);P,w,T,L,B=signed(raw)
    assert not P[0] and w==3 and check_er_native(raw,P[1:])
    dense+=2
print("actual connected clique fixtures",dense,"primal and incidence clique minor order",12,"SAT 0/UNSAT 3")
