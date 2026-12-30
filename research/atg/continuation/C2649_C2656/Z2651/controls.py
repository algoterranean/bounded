"""Actual historical marked SAT Val controls for one parallel witness-isolation batch."""
from pathlib import Path
import sys,random,itertools,math
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
W=3
raw_checks=pair_checks=bit_checks=base_checks=unique_hits=hash_cells=prime_hits=prime_checks=0
rng=random.Random(2651)
def word(cs):return bytes(Q.mark(N.encode_formula(cs)))
def vals(cs,width):
    global raw_checks
    f=word(cs);ans=[]
    for a in range(1<<width):
        w=bytes(Q.mark(tuple((a>>j)&1 for j in range(width))))
        good=bool(Q.val(f,w))
        assert good==all(any(bool(a>>j&1)==v for j,v in cl) for cl in cs)
        raw_checks+=1
        if good:ans.append(a)
    return ans
def forbid(a,width,off=0):
    return [(j+off,not bool(a>>j&1)) for j in range(width)]
def shifted(cs,k):
    return [[(j+k,v) for j,v in c] for c in cs]
for s in range(24):
    hidden=rng.randrange(1<<W)
    cs=[[(W-1,True),(W-1,False)]]
    if s%7==0:cs += [[(0,True)],[(0,False)]]
    else:
        for _ in range(s%5):
            j=rng.randrange(W)
            cs.append([(j,bool(hidden>>j&1)),(rng.randrange(W),bool(rng.randrange(2)))])
    S=vals(cs,W);base_checks+=1
    if S:
        # choose rank so |S|/2^k ∈ (1/4,1/2]
        k=len(S).bit_length()+1
        if len(S)*4==1<<k:k-=1
    else:k=2
    for _ in range(24):
        rows=[rng.randrange(1<<W) for i in range(k)]
        offset=[rng.randrange(2) for i in range(k)]
        def hit(a):return all(((a&r).bit_count()%2)==b for r,b in zip(rows,offset))
        hcs=cs+[forbid(a,W) for a in range(1<<W) if not hit(a)]
        cell=vals(hcs,W);hash_cells+=1
        assert cell==[a for a in S if hit(a)]
        paircs=hcs+shifted(hcs,W)
        for a in range(1<<W):
            paircs.append(forbid(a,W)+forbid(a,W,W))
        # Each pair query genuinely has two distinct satisfying assignments.
        pairs=vals(paircs,2*W)
        assert bool(pairs)==(len(cell)>1)
        assert len(pairs)==len(cell)*(len(cell)-1)
        pair_checks+=1
        bqs=[]
        for j in range(W):
            bit=bool(vals(hcs+[[(j,True)]],W))
            assert bit==any(a>>j&1 for a in cell)
            bqs.append(bit);bit_checks+=1
        if len(cell)==1:
            a=sum(int(b)<<j for j,b in enumerate(bqs))
            assert cell==[a] and a in S
            assert a in vals(cs,W)
            unique_hits+=1
    # Deterministic sparse modular isolation example. Real CNF queries
    # use truth table exclusion only because W is tiny.
    if S:
        for p in [2,3,5,7,11]:
            if len({a%p for a in S})!=len(S):continue
            for r in range(p):
                modcs=cs+[forbid(a,W) for a in range(1<<W) if a%p!=r]
                cell=vals(modcs,W);prime_checks+=1
                assert len(cell)<=1
                if cell:
                    reconstruct=sum((1<<j) for j in range(W) if vals(modcs+[[(j,True)]],W))
                    assert cell==[reconstruct] and reconstruct in S
                    prime_hits+=1
            break
print("actual raw Val evaluations",raw_checks,"base witness queries",base_checks)
print("affine hash cells",hash_cells,"actual pair-distinct queries",pair_checks,"parallel bit queries",bit_checks,"unique recovered witnesses",unique_hits)
print("deterministic sparse residue cells",prime_checks,"unique recovered witnesses",prime_hits)
