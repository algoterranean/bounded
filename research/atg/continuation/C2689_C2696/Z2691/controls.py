"""Actual native marked view pinning, complete toy roster proof certificates, path decomposition."""
from pathlib import Path
import sys,itertools,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
rng=random.Random(2691)
checks=pins_count=positive=negative=er_records=ef_bits=views_covered=0
def raw(cs):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in sorted(c)] for c in cs])))
def width(cs):return max([abs(x) for c in cs for x in c]+[0])
def aw(a,n):return bytes(Q.mark(tuple((a>>j)&1 for j in range(n))))
def vals(cs):
    global checks
    f=raw(cs);n=width(cs);out=[]
    for a in range(1<<n):
        b=bool(Q.val(f,aw(a,n)))
        assert b==all(any(bool((a>>(abs(x)-1))&1)==(x>0) for x in c) for c in cs)
        checks+=1
        if b:out.append(a)
    return out
def pin(cs,coords,pat):
    return cs+[frozenset((i if b else -i,)) for i,b in zip(coords,pat)]
def view(a,coords):return tuple(bool(a>>(i-1)&1) for i in coords)
def refute_small(cs):
    global er_records
    # Actual full blocking clauses via weakening a violated original
    # clause, then literal resolution of all assignments.
    n=width(cs);db=list(map(frozenset,cs));idx={c:i for i,c in enumerate(db)};rec=[]
    for a in range(1<<n):
        C=frozenset(j+1 if not (a>>j&1) else -(j+1) for j in range(n))
        if C not in idx:
            i=next(i for i,c in enumerate(db[:len(cs)]) if c<=C)
            rec.append(['w',i,sorted(C)]);idx[C]=len(db);db.append(C)
    for k in range(n,0,-1):
        for i in range(1<<(k-1)):
            C=frozenset(j+1 if not(i>>j&1) else -(j+1) for j in range(k-1))
            if C not in idx:
                A=C|{k};B=C|{-k};rec.append(['s',idx[A],idx[B],k,sorted(C)])
                idx[C]=len(db);db.append(C)
    er=EF.N.encode_proof(rec,idx[frozenset()])
    assert EF.N.check_er_native(raw(cs),er)
    er_records+=len(rec)
    return er
for t in range(24):
    n=3+t%2
    cs=[frozenset((n,-n))]
    for _ in range(2+t%5):
        vs=rng.sample(range(1,n+1),rng.randrange(1,min(3,n)+1))
        cs.append(frozenset(x if rng.randrange(2) else -x for x in vs))
    coords=tuple(sorted(rng.sample(range(1,n+1),2)))
    orig=vals(cs);roster={}
    for pat in itertools.product((False,True),repeat=len(coords)):
        fixed=pin(cs,coords,pat);assert width(fixed)==n
        actual=vals(fixed)
        assert actual==[a for a in orig if view(a,coords)==pat]
        pins_count+=1
        if actual:
            roster[pat]=actual[0]
            assert Q.val(raw(cs),aw(actual[0],n));positive+=1;checks+=1
        else:
            er=refute_small(fixed);negative+=1
            if negative<=2:
                q=EF.convert(raw(fixed),er)
                assert EF.check_ef(raw(fixed),q) and not EF.check_ef(raw(fixed),q[:-1])
                ef_bits+=len(q)
    for a in orig:
        assert view(roster[view(a,coords)],coords)==view(a,coords)
        views_covered+=1
# Exact full toy proof-code cap on actual negative-CNF fixture.
P=R/'C2545_C2552/R2545';neg=(P/'small.raw.bits').read_bytes();q=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(neg,q) and not EF.check_ef(neg,q[:-1])
for i in range(1<<len(neg)):
    p=bytes((i>>j)&1 for j in range(i.bit_length()))
    assert not EF.check_ef(neg,p)
# Two-stage toy: stage1 raw source forced bit1 true, bit2 free.
# View includes only bit2; stage2 source depends on its bit.
# Stage2 empty clause admits no actual k=1 receipt (checked above);
# stage2 empty CNF has genuine marked witness and no sound proof of negation.
F1=[frozenset((1,)),frozenset((2,-2))]
a1=vals(F1);v1={view(a,(2,)):a for a in a1};paths=0
for flag in [False,True]:
    def stage2(pat):return [] if flag and pat==(True,) else [frozenset()]
    full=[(a,b) for a in a1 for b in vals(stage2(view(a,(2,))))]
    compressed=[(v1[p],b) for p in v1 for b in vals(stage2(p))]
    assert bool(full)==bool(compressed)
    paths+=len(v1)
# Exhausted case: stage1 has two possible views, stage2 proof domain
# and falsifier domain empty at cap1. Compile finite tested relation of
# stage2 as empty clause; selector OR of two view paths.
# Select flags 3,4, private local inputs in separate copies.
guard=[frozenset((3,4)),frozenset((-3,)),frozenset((-4,))]
assert not vals(guard)
er=refute_small(guard);guardef=EF.convert(raw(guard),er)
assert EF.check_ef(raw(guard),guardef) and not EF.check_ef(raw(guard),guardef[:-1])
print("actual marked Val checks",checks,"pinned views",pins_count,
      "positive roster rows",positive,"negative actual ER rows",negative,
      "all original witnesses covered by same-view roster",views_covered)
print("native ER records",er_records,"selected pinned EF bits",ef_bits,
      "full actual c=1 proof-code rejections",1<<len(neg))
print("two-stage exact view path controls",paths,"empty guard actual ER bits",len(er),
      "guard accepted EF bits",len(guardef))
