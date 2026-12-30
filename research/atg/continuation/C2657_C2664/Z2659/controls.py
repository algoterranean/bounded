"""Actual marked raw range inversion and EF roster controls (tiny exhaustive fixtures)."""
from pathlib import Path
import sys,random,itertools
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
rng=random.Random(2659)
N=Q.N
rc=pc=pchecks=prefixqs=rosters=0
def encode(cs):return bytes(Q.mark(N.encode_formula(cs)))
def witness(a,w):return bytes(Q.mark(tuple((a>>j)&1 for j in range(w))))
def sat(cs,w):
    global rc
    raw=encode(cs); hits=[]
    for a in range(1<<w):
        v=bool(Q.val(raw,witness(a,w)))
        assert v==all(any(bool(a>>j&1)==b for j,b in c) for c in cs)
        rc+=1
        if v:hits.append(a)
    return hits
def compile_row(g,b,m,k):
    return [[(k*m+m-1,True),(k*m+m-1,False)]] + [[(k*m+j,not bool(a>>j&1)) for j in range(m)]
            for a in range(1<<m) if g[a]!=b]
def prefix_query(g,bs,m):
    global prefixqs
    cs=[]
    for i,b in enumerate(bs):cs+=compile_row(g,b,m,i)
    prefixqs+=1
    return bool(sat(cs,m*len(bs)))
for m in (1,2):
  for _ in range(24):
    g=[rng.randrange(1<<(m+1)) for a in range(1<<m)]
    bs=[rng.randrange(1<<(m+1)) for a in range(4)]
    for b in bs:
        hs=sat(compile_row(g,b,m,0),m)
        assert hs==[a for a in range(1<<m) if g[a]==b]
        pc+=1
    assert sum(b not in set(g) for b in range(1<<(m+1)))>=1<<m
    statuses=[b in g for b in bs]
    for k in range(5):
        assert prefix_query(g,bs[:k],m)==all(statuses[:k])
    if not all(statuses):
        lo,hi=0,len(bs)
        while hi-lo>1:
            mid=(hi+lo)//2
            if prefix_query(g,bs[:mid],m):lo=mid
            else:hi=mid
        assert bs[hi-1] not in set(g)
        rosters+=1
# Actual negative-CNF EF fixture: exhaustive c=1 proof cap.
P=R/'C2545_C2552/R2545'
raw=(P/'small.raw.bits').read_bytes();proof=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(raw,proof) and not EF.check_ef(raw,proof[:-1])
for i in range(1<<len(raw)):
    b=bytes((i>>j)&1 for j in range(i.bit_length()))
    assert not EF.check_ef(raw,b)
    pchecks+=1
assert len(proof)>len(raw)
print("actual marked range Val assignments",rc,"individual inversion queries",pc,
      "actual paid conjunction prefix queries",prefixqs,"missing outputs recovered",rosters)
print("actual native EF accepted historical proof and truncated rejection",2,
      "literal c=1 candidate proof rejections",pchecks)
