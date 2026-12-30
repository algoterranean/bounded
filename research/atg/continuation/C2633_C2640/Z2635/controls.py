"""Actual marked Val YES-mask maximization and omitted-row query controls."""
from pathlib import Path
import sys,random
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
W=3;T=4
def word(cs):return bytes(Q.mark(N.encode_formula(cs)))
def witness(a,n):return bytes(Q.mark(tuple((a>>j)&1 for j in range(n))))
def valf(f,a,n):return bool(Q.val(f,witness(a,n)))
checks=masks=omitted_checks=projections=extensions=boundaries=0
for seed in range(32):
    rng=random.Random(seed+2635)
    rows=[]
    for i in range(T):
        clauses=[[(W-1,True),(W-1,False)]]
        if (seed+i)%3==0:clauses += [[(0,True)],[(0,False)]]
        elif (seed+i)%3==1:
            a=rng.randrange(1<<W)
            clauses += [[(j,bool(a>>j&1))] for j in range(W)]
        else:
            clauses += [[(rng.randrange(W),bool(rng.randrange(2))) for _ in range(3)] for j in range(3)]
        f=word(clauses)
        sat=[]
        for a in range(1<<W):
            b=valf(f,a,W)
            assert b==all(any(bool(a>>j&1)==v for j,v in cl) for cl in clauses)
            checks+=1
            if b:sat.append(a)
        rows.append((clauses,f,sat))
    truth=sum(1<<i for i,r in enumerate(rows) if r[2])
    packs={}
    # Distinct occurrence masks, each valid pack has actual selected YES values.
    for mask in range(1<<T):
        masks+=1
        if mask & ~truth:continue
        pack={i:min(rows[i][2]) for i in range(T) if mask>>i&1}
        assert all(valf(rows[i][1],a,W) for i,a in pack.items())
        packs[mask]=pack
        # Literal omitted-row query: OR of selector-gated residual clauses.
        omitted=[i for i in range(T) if not(mask>>i&1)]
        cs=[[(W+T-1,True),(W+T-1,False)],[(W+i,True) for i in omitted]]
        for i in range(T):
            if i not in omitted:cs.append([(W+i,False)])
            for cl in rows[i][0]:
                cs.append([(W+i,False)]+cl)
        query=word(cs)
        found=[]
        for a in range(1<<(W+T)):
            got=valf(query,a,W+T)
            sel=[i for i in range(T) if a>>(W+i)&1]
            expected=bool(sel) and all(i in omitted and valf(rows[i][1],a&((1<<W)-1),W) for i in sel)
            assert got==expected
            omitted_checks+=1
            if got:
                i=sel[0];z=a&((1<<W)-1)
                assert i in omitted and valf(rows[i][1],z,W)
                projections+=1;found.append((i,z))
                extended=dict(pack);extended[i]=z
                assert len(extended)==mask.bit_count()+1
                assert all(valf(rows[j][1],v,W) for j,v in extended.items())
                extensions+=1
        assert bool(found)==bool(truth&~mask)
    max_mask=max(packs,key=int.bit_count)
    assert max_mask==truth
    P=lambda k:any(mask.bit_count()>=k for mask in packs)
    assert P(0) and not P(T+1)
    boundary=next(k for k in range(T+1) if P(k) and not P(k+1))
    assert boundary==truth.bit_count()
    boundaries+=1
print("roster actual Val evaluations",checks,"candidate masks",masks,"maximal prefix boundaries",boundaries)
print("literal omitted-selector query checks",omitted_checks,"actual witness projections",projections,"count-increasing appends",extensions)
