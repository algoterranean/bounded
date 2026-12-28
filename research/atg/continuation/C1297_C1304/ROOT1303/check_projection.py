"""Exact small GF(2) PC closure and projected affine witness controls.

These tests illustrate the algorithm, not an asymptotic PC lower-bound proof.
"""
from itertools import combinations_with_replacement,product
from pathlib import Path
import random,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import encode_formula,raw_verify

def insert(basis,v):
    while v:
        k=v.bit_length()-1
        if k in basis: v^=basis[k]
        else:
            basis[k]=v
            return True
    return False

def clause_poly(clause):
    p={()}
    for i,pos in clause:
        q={tuple(sorted(mon+(i,))) for mon in p}
        p=q^p if pos else q  # positive literal false iff x_i=0
    return p

def degree_closure(n,d,cnf):
    mon=[u for j in range(d+1) for u in combinations_with_replacement(range(n),j)]
    index={u:j for j,u in enumerate(mon)}
    basis={}
    axioms=[clause_poly(c) for c in cnf if len(c)<=d]+[{(i,), (i,i)} for i in range(n)]
    for p in axioms:
        if all(len(u)<=d for u in p):
            insert(basis,sum(1<<index[u] for u in p))
    low=sum(len(u)<d for u in mon)
    def mul(v,j):
        w=0
        while v:
            b=v&-v; v^=b
            u=mon[b.bit_length()-1]
            w^=1<<index[tuple(sorted(u+(j,)))]
        return w
    while True:
        grew=False
        # Since pivots ordered by total degree, the low-pivot rows are
        # a basis of the intersection with the <= D-1 subspace.
        for k,v in list(basis.items()):
            if k<low:
                for j in range(n):
                    grew |= insert(basis,mul(v,j))
        if not grew: break
    return mon,basis

def affine_projection(n,k,eqs):
    # eq coefficient vector with highest pivot, second component rhs.
    rows={}
    for v,r in eqs:
        while v:
            j=v.bit_length()-1
            if j in rows:
                u,s=rows[j];v^=u;r^=s
            else:
                rows[j]=(v,r);break
        if not v and r: return None
    free=[j for j in range(n) if j not in rows]
    def solve(x):
        for j,(v,r) in sorted(rows.items()):
            bit=((v&x).bit_count()&1)^r
            x |= bit<<j
        return x
    p=solve(0)
    mask=(1<<k)-1
    proj={}
    for j in free: insert(proj,(solve(1<<j)^p)&mask)
    return p&mask,list(proj.values())

def enum_affine(p,vecs):
    vals=[p]
    for v in vecs: vals += [x^v for x in vals]
    return set(vals)

def to_int(a):return sum(int(b)<<j for j,b in enumerate(a))
def from_int(x,n):return tuple((x>>j)&1 for j in range(n))
def eval_poly(v,a,mon):
    res=0
    while v:
        b=v&-v;v^=b
        res ^= int(all(a[i] for i in mon[b.bit_length()-1]))
    return res

rng=random.Random(1303)
model_checks=0;project_checks=0;recovery_checks=0
for n in range(1,6):
    for trial in range(40):
        # Tautologies establish all original unary variable slots.
        cnf=[((j,True),(j,False)) for j in range(n)]
        cnf += [tuple((rng.randrange(n),bool(rng.getrandbits(1))) for _ in range(rng.randrange(1,4)))
                for _ in range(rng.randrange(8))]
        raw=encode_formula(cnf)
        true=[a for a in product((0,1),repeat=n) if raw_verify(raw,a)]
        for d in (1,2,3):
            mon,basis=degree_closure(n,d,cnf)
            for a in true:
                for poly in basis.values():
                    assert eval_poly(poly,a,mon)==0
                    model_checks+=1
            eqs=[(v>>1,v&1) for j,v in basis.items() if j<=n]
            for k in range(n+1):
                ans=affine_projection(n,k,eqs)
                exact={x&((1<<k)-1) for x in range(1<<n)
                       if all(((v&x).bit_count()&1)==r for v,r in eqs)}
                computed=set() if ans is None else enum_affine(*ans)
                assert computed==exact
                assert {to_int(a)&((1<<k)-1) for a in true} <= computed
                project_checks+=1
                if k==n and ans is not None:
                    found=[w for w in computed if raw_verify(raw,from_int(w,n))]
                    assert bool(found)==bool(true)
                    recovery_checks+=1
# Crucial independent projected-nullity illustration: w fixed, y free.
for n in range(2,12):
    ans=affine_projection(n,1,[(1,1)])
    assert ans==(1,[])   # N-1 auxiliary free directions disappear.
    project_checks+=1
print(f"{model_checks} genuine-model PC soundness controls; {project_checks} affine projection controls; {recovery_checks} final raw Val recovery controls.")
