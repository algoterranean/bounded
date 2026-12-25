"""Finite tests of proof-certified row dominance, projection and common consequences."""
import itertools as it
import random
def closure(H, P):
    S=set(P)
    while True:
        n=len(S)
        for B,v in H:
            if B<=S:
                if v is None:return None
                S.add(v)
        if n==len(S):return S

def feasible(H,S,g,rows):
    return all(not B<=S or v in S for B,v in H) and (g not in S or any(D<=S for D in rows))

def main():
    rng=random.Random(556); tests=dead=deletions=collapsed=conseq=0
    for _ in range(400):
        n=8; g=0
        H=[(set(rng.sample(range(n),rng.randrange(3))),rng.choice([None]+list(range(n)))) for _ in range(10)]
        R=[set(rng.sample(range(n),rng.randrange(1,4))) for _ in range(4)]
        universe=[{i for i in range(n) if mask>>i&1} for mask in range(1<<n)]
        orig=[S for S in universe if feasible(H,S,g,R)]
        C=[closure(H,{g}|r) for r in R]
        live=[S for S in C if S is not None]
        if not live:
            assert all(g not in S for S in orig);collapsed+=1
        else:
            common=set.intersection(*live)
            for v in common:
                assert all(g not in S or v in S for S in orig);conseq+=1
        for i,ci in enumerate(C):
            for j,rj in enumerate(R):
                if i==j: continue
                if ci is None or rj<=ci:
                    reduced=R[:i]+R[i+1:]
                    assert orig==[S for S in universe if feasible(H,S,g,reduced)]
                    deletions+=1;dead+=int(ci is None)
        for j,rj in enumerate(R):
            if all(ci is None or rj<=ci for ci in C):
                assert orig==[S for S in universe if feasible(H,S,g,[rj])]
                collapsed+=1
        tests+=len(universe)
    # zero-case identities abstract actual E consequences: A -> B1, A -> !B0;
    # compare complete truth projection of literal genuine guarded equations.
    A,B1,B0=0,1,2
    H=[({A},B1),({A,B0},None)]
    universe=[{i for i in range(3) if v>>i&1} for v in range(8)]
    orig=[S for S in universe if feasible(H,S,3,[{A},{B1}]) and all(not b<=S or h in S for b,h in H) and (A in S or B1 in S) and (A in S or B0 in S)]
    reduced=[S for S in universe if all(not b<=S or h in S for b,h in H) and B1 in S and (A in S or B0 in S)]
    assert orig==reduced and any(A in S and B0 not in S for S in reduced) and any(B0 in S and A not in S for S in reduced)
    print('L556 dominance controls 400 stages',tests,'valuations',deletions,'deletions',dead,'inactive-only',collapsed,'collapses',conseq,'common implications; constructor projection 2')
if __name__=='__main__':main()
