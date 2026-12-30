"""Actual historical raw-CNF designated failure polynomial over F2."""
from pathlib import Path
from itertools import combinations, product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2009_C2016/G2012"))
import outer as Q

def add(a,b): return a^b
def mul(a,b):
    out=set()
    for x in a:
        for y in b:
            z=x|y
            if z in out: out.remove(z)
            else: out.add(z)
    return out
def evalpoly(a,theta): return sum((m&theta)==m for m in a)&1
def coefficient(raw,clause,padded):
    poly={0}
    for idx,sign in clause:
        # actual bit output = constant + sum theta_bit for F input positions with 1
        terms={1<<(idx*(padded+1))}
        for j,x in enumerate(raw):
            if x: terms.add(1<<(idx*(padded+1)+1+j))
        # false literal iff output != sign.
        if sign: terms ^= {0}
        poly=mul(poly,terms)
    return poly
def affine(raw,theta,width,padded):
    return tuple(((theta>>(i*(padded+1)))&1)^
                 (sum((theta>>(i*(padded+1)+j+1))&1 for j,x in enumerate(raw) if x)&1)
                 for i in range(width))
def addbasis(row,basis):
    a=set(row)
    while a:
        p=max(a)
        if p not in basis:
            basis[p]=a
            return True
        a ^= basis[p]
    return False

C=[((i,s),) for i in range(2) for s in (0,1)]
C += [((0,i),(1,j)) for i,j in product((0,1),repeat=2)]
all_rows=[]
for size in (1,2):
    for C0 in combinations(C,size):
        clauses=tuple(C0)+(((1,0),(1,1)),)
        raw=bytes(Q.mark(Q.N.encode_formula(clauses)))
        ws=[w for w in product((0,1),repeat=2) if Q.val(raw,bytes(Q.mark(w)))]
        if not ws: continue
        w=ws[0]
        for j,cl in enumerate(clauses):
            all_rows.append((raw,w,j,cl))
padded=max(len(r[0]) for r in all_rows)
vectors=[coefficient(raw,cl,padded) for raw,w,j,cl in all_rows]
basis={};sel=[i for i,p in enumerate(vectors) if addbasis(p,basis)]
for p in vectors: assert not addbasis(p,basis)
rng=random.Random(2519)
checks=0;committees=0;all_success=0
for _ in range(1024):
    theta=rng.getrandbits(2*(padded+1))
    fails=[]
    for i,(F,w,j,cl) in enumerate(all_rows):
        out=affine(F,theta,2,padded)
        failed=all(out[v]!=s for v,s in cl)
        assert bool(evalpoly(vectors[i],theta))==failed
        assert Q.val(F,bytes(Q.mark(w)))
        checks+=1
        if failed: fails.append(i)
    cover=[i for i in sel if evalpoly(vectors[i],theta)]
    assert bool(cover)==bool(fails)
    if cover:
        F,w,j,cl=all_rows[cover[0]]
        assert not Q.val(F,bytes(Q.mark(affine(F,theta,2,padded))))
        committees+=1
    else:
        assert all(Q.val(F,bytes(Q.mark(affine(F,theta,2,padded)))) for F,w,j,cl in all_rows)
        all_success+=1
print(f'Actual marked rows {len(all_rows)}, affine parameter bits {2*(padded+1)}, actual independent row basis {len(sel)}.')
print(f'Literal failure/Val polynomial controls {checks}; candidate committee hits {committees}, full success {all_success}.')
