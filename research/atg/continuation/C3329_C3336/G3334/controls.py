"""Actual marked raw Val tests for tagged positive-only transcripts.
Finite unit-CNF source has locally verified contradictory-pair witnesses;
not a general NP=coNP solver or native O."""
from pathlib import Path
from itertools import product,combinations
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def raw(C):return tuple(N.encode_formula(C))
def width(C):return max((i+1 for c in C for i,_ in c),default=0)
def vv(C,a):return bool(N.raw_verify(raw(C),tuple(a)))
def all_witnesses(C):
    return tuple(a for a in product((0,1),repeat=width(C)) if vv(C,a))
def source_sat(C):
    return bool(all_witnesses(C))

def tagged(C):
    # t=1 selects actual SAT witness bits, t=0 selects a genuine
    # conflicting pair of input units. Pair data are local syntax.
    t=2;members=list(combinations(range(len(C)),2))
    G=[[(t,0)]+list(c)for c in C]
    z=list(range(3,3+len(members)))
    # At least one negative receipt marker if t=0.
    G.append([(t,1)]+[(j,1)for j in z])
    for j,(a,b) in zip(z,members):
        valid=C[a][0][0]==C[b][0][0] and C[a][0][1]!=C[b][0][1]
        if not valid:G.append([(j,0)])
    return G,t,members

def second(w):
    # Actual query depends on all earlier response bits (not just tag).
    c=sum(w)%2
    return [[(0,w[2])],[(1,c)]]

def replay(C,ws):
    if len(ws)!=2:return None
    first,other=ws;G,t,_=tagged(C)
    if not vv(G,first):return None
    if not vv(second(first),other):return None
    return bool(first[t])

formula_count=positive_count=negative_count=first_checks=accepted=corrupt=adapt=0
opts=((0,0),(0,1),(1,0),(1,1))
for m in range(1,4):
    for L in product(opts,repeat=m):
        C=[[l]for l in L];truth=source_sat(C)
        G,t,pairs=tagged(C);widthG=width(G)
        sols=[];second_keys=set()
        for a in product((0,1),repeat=widthG):
            good=vv(G,a);first_checks+=1
            if not good:continue
            assert bool(a[t])==truth
            if a[t]:
                assert vv(C,a[:width(C)])
            else:
                marked=[i for i,b in enumerate(a[3:])if b]
                assert marked
                for i in marked:
                    j,k=pairs[i]
                    assert C[j][0][0]==C[k][0][0] and C[j][0][1]!=C[k][0][1]
            H=second(a);key=raw(H);second_keys.add(key)
            for z in all_witnesses(H):
                assert replay(C,(a,z))==truth
                accepted+=1
                wrong=(1-z[0],z[1]);assert replay(C,(a,wrong)) is None
                corrupt+=1
            sols.append(a)
        assert sols
        adapt+=int(len(second_keys)>1)
        formula_count+=1;positive_count+=int(truth);negative_count+=int(not truth)
# A valid canonical witness alone cannot justify replay soundness.
C=[[(0,1)]];query=[[(0,0),(0,1)]]
assert source_sat(C)
assert vv(query,(1,)) and vv(query,(0,))
# Controller uses the witness bit as decision, so on this positive
# input alternate valid local transcript falsely says NO.
assert bool((1,)[0]) and not bool((0,)[0])
print('tagged guaranteed-positive native source formulas',formula_count,'SAT',positive_count,'UNSAT',negative_count)
print('actual tagged Val assignments checked',first_checks,'valid adaptive completed transcripts',accepted,
      'corrupt second receipts rejected',corrupt,'sources with genuinely varied second query',adapt)
print('canonical-only dependence: 2 actual valid witnesses give opposite decisions on same positive raw input; local replay insufficient')
