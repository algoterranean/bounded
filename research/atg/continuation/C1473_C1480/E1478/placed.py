"""Actual E1470 nested diagram -> source gate DAG -> placed arithmetic tensors.
No external dependencies. Read native checker output, never infer acceptance
from a guessed truth table. Sparse tensors share the 3-leg placement.
"""
import ast
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
from math import prod

HERE = Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--source-log",type=Path,default=HERE/"SourceExport.log")
parser.add_argument("--output",type=Path,default=HERE/"placed_model.json")
args=parser.parse_args()
raw=args.source_log.read_text()
rows = ast.literal_eval(raw[:raw.index("\n'ATG.")].strip())
assert len(rows) == 4 and all(len(r) == 16 for r in rows)
# a,b; four formula-is-tautology labels; four actual Q flags; exact
# pair congruence; full verifier; four original packed trace lengths.
R = {(r[0], r[1]): r for r in rows}
assert set(R) == set(product(range(2), repeat=2))
for (a,b),r in R.items():
    assert r[2:6] == [1,1,1-a,b]
    assert r[6:10] == r[2:6]       # actual Q on every evaluated call
    assert r[10] == 1              # exact pair congruence
    assert r[11] == prod(r[6:10])
    assert r[12:] == [125]*4       # actual original packed certificates
assert sum(r[11] for r in rows) == 1

# Three sites: first witness bit L at 0, second R at 2, actual
# later-call Q flags U at 1. Third leg has one slot per pair of flags.
# The anchor denotes the actual accepted branch, but is a separate
# coordinate; acceptance count excludes anchor.
shape=(3,3,5)
anchor=(0,0,0)
coords={ (a,b):(1+a,1+b,1+2*r[8]+r[9]) for (a,b),r in R.items() }
assert len({k[2] for k in coords.values()})==4
assert len({k[:2] for k in coords.values()})==4
pbase=6
T={anchor:1, **{coords[a,b]:pbase if r[11] else pbase**3 for (a,b),r in R.items()}}
baseline={anchor:1, **{k:pbase**3 for k in coords.values()}}
passing=coords[0,1]
assert T[passing]==6 and sum(w==6 for w in T.values())==1
labels={anchor:(0,1), **{k:ab for ab,k in coords.items()}}

def add(*xs):
    out=Counter()
    for x in xs: out.update(x)
    return {k:v for k,v in out.items() if v}

def neg(x): return {k:-v for k,v in x.items()}
def sub(x,y): return add(x,neg(y))
def scale(x,c): return {k:c*v for k,v in x.items() if c*v}
def val(x,p):
    assert x
    e=0
    while x%p==0:
        x//=p
        e+=1
    return e

def vmin(x,p):
    return min((val(v,p) for v in x.values()), default=float("inf"))

# Every source Boolean gate represented in one common placed tensor space.
# Weight embedding E(f)_k = w_k f(k). Shared bilinear AND has equality
# on each site, divided by w_k on site U (U-label uniquely identifies k).
# This is a genuine product of 3 local rational bilinear maps after
# regrouping corresponding legs. Verify exact all 3 coordinates.
weights_by_u={k[2]:w for k,w in T.items()}
def embed(f):
    return {k:w*f(*labels[k]) for k,w in T.items() if f(*labels[k])}

def AND(X,Y):
    z=Counter()
    for a,x in X.items():
        for b,y in Y.items():
            if a==b: z[a]+=Q(x*y,weights_by_u[a[2]])
    assert all(v.denominator==1 for v in z.values())
    return {k:int(v) for k,v in z.items() if v}

def NOT(X): return sub(T,X)
def MUX(X,Y,Z): return add(AND(X,Y),AND(NOT(X),Z))
A=embed(lambda a,b:a)
B=embed(lambda a,b:b)
ONE=T
ZERO={}
# Actual shared Skolem assignment-bit map keyed by the actual challenge
# tags EMPTY, AYES, OTHER. The three occurrence-local constants select
# the same map; the full reply's other fields are fixed in this slice.
def S(tag_empty,tag_ayes): return MUX(tag_empty,A,MUX(tag_ayes,B,ZERO))
assert S(ONE,ZERO)==A and S(ZERO,ONE)==B and S(ZERO,ZERO)==ZERO
# Formula-tautology selectors, reflecting actual nested Expr.ifHead.
F1=ONE; F2=ONE; F3=MUX(A,ZERO,ONE); F4=MUX(B,ONE,ZERO)
for idx,F in enumerate((F1,F2,F3,F4)):
    assert F==embed(lambda a,b:R[a,b][2+idx])
# Actual Q characteristic on this finite slice is the same formula tag
# for all four calls (real records/flags from Lean), not a universal Q map.
Qflags=(F1,F2,F3,F4)
for idx,X in enumerate(Qflags):
    assert X==embed(lambda a,b:R[a,b][6+idx])
C=AND(AND(Qflags[0],Qflags[1]),AND(Qflags[2],Qflags[3]))
assert C==embed(lambda a,b:R[a,b][11])
# Acceptance equation c_Q=1: all operations are exact, ground residual
# lives in three rejected ordinary branches; anchor is successful.
res=sub(ONE,C)
assert len(res)==3 and set(res.values())=={216}
# On ACTUAL weighted source labels the divisions provably cancel:
# res lies in the rejected-coordinate ideal and multiplication by a
# weighted embedded Boolean node preserves that ideal and valuation.
weighted_nodes=[ONE,ZERO,A,B,*Qflags,C]
weighted_checks=0
for node in weighted_nodes:
    z=AND(res,node)
    assert set(z)<=set(res) and all(x%216==0 for x in z.values())
    weighted_checks+=1

# Explicit source-derived 2-term local model and integral product map.
# S = e_0⊗e_0⊗e_0+e_1⊗e_1⊗e_1; local maps preserve anchor
# and send the second term to the true passing branch, scale coefficient
# 6 on the third leg. G = T - transformed S, E_real=0.
Sdiag={(0,0,0):1,(1,1,1):1}
maps=[]
for leg,n in enumerate(shape):
    M=[[0,0] for _ in range(n)]
    M[0][0]=1
    M[passing[leg]][1]=6 if leg==2 else 1
    maps.append(M)
def apply_local(S,M):
    z=Counter()
    for ijk,w in S.items():
        for abc in product(*(range(len(m)) for m in M)):
            z[abc]+=w*prod(M[j][abc[j]][ijk[j]] for j in range(3))
    return {k:v for k,v in z.items() if v}
X=apply_local(Sdiag,maps)
G=sub(T,X)
assert X==C and G==res
assert all(v%216==0 for v in G.values())
assert add(X,G)==T
# Map denominators: actual AND's local U-map needs 1/216 on
# high-weight slots; cannot claim denominator loss 0.
for p in (2,3):
    assert vmin(res,p)==3
    assert max(val(w,p) for w in weights_by_u.values())==3
    # multiplying residual by the other argument ONE cancels weights,
    # but taking a generic unit-supported argument incurs full loss:
    k=next(iter(res))
    assert AND(res,{k:1})=={k:1}  # mapped residual becomes primitive
    assert vmin(AND(res,{k:1}),p)==0

# Power arithmetic. Each nonzero term has a unique U label and pair
# of L,R labels. U|(L,R) flattening is rectangular diagonal:
# exact minimal rank mod p^s = number of valuation exponents <s.
def counts(xs,n):
    C=Counter({0:1})
    for _ in range(n):
        C=Counter({k:sum(C.get(k-e,0)*m for e,m in xs.items()) for k in range(max(C)+max(xs)+1)})
    return +C

def weighted(c,p): return sum(Q(m,p**v) for v,m in c.items())
def check_power(p,N):
    ex=Counter(val(w,p) for w in T.values())
    ey=Counter(val(w,p) for w in baseline.values())
    cn=counts(ex,N); dn=counts(ey,N)
    assert sum(cn.values())==sum(dn.values())==5**N
    assert weighted(cn,p)==weighted(ex,p)**N
    assert weighted(dn,p)==weighted(ey,p)**N
    assert weighted(cn,p)/weighted(dn,p)==(weighted(ex,p)/weighted(ey,p))**N
    for s in range(1,3*N+2):
        # independent witness-term enumeration, no rank solver oracle
        explicit=sum(sum(seq)<s for seq in product([0,1,3,3,3],repeat=N))
        assert explicit==sum(m for e,m in cn.items() if e<s)
    # At growing precision s=N+1 truncate by TOTAL valuation. The
    # explicit rank-K integral local image has K≤(15/4)^N <5^N.
    K=sum(m for e,m in cn.items() if e<=N)
    assert K<=Q(15,4)**N
    # residual power vs actual difference: high single residual survives
    assert vmin(res,p)*N==3*N
    # coordinate (one rejected branch, then anchors) in T^N-C^N
    assert val(next(iter(res.values()))*1**(N-1),p)==3
    return cn,dn

total=0
for p in (2,3):
    for N in range(1,7):
        check_power(p,N)
        total+=3*N+1
    ex=Counter(val(w,p) for w in T.values())
    ey=Counter(val(w,p) for w in baseline.values())
    ratio=weighted(ex,p)/weighted(ey,p)
    assert ratio==({2:Q(5,4),3:Q(39,31)}[p])
    print(f"p={p} base precision ranks 1,2,2,5; baseline 1,1,1,5; exact weighted-flattening gap {ratio}; residual v=3, mapped loss=3")
print(f"{total} explicitly enumerated precision-power controls, N=1..6; {weighted_checks} weighted actual-node mapped-ideal controls; source mass 1/4; formula-cache mass 0/2")
out={
 "source":"SourceExport.log, actual E1470 native four-call canonical diagram",
 "sites":[{"name":"first witness L","position":0,"dimension":3},
          {"name":"second witness R","position":2,"dimension":3},
          {"name":"Q selector pair U","position":1,"dimension":5}],
 "tensor":[[*k,w] for k,w in sorted(T.items())],
 "baseline":[[*k,w] for k,w in sorted(baseline.items())],
 "mapped_local_model":[[*k,w] for k,w in sorted(X.items())],
 "residual":[[*k,w] for k,w in sorted(G.items())],
 "rank2_model":[[*k,w] for k,w in sorted(Sdiag.items())],
 "local_maps":maps,
 "real_residual":[],
 "source_acceptance_rows":rows,
}
args.output.write_text(json.dumps(out,indent=2)+"\n")
