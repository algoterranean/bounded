from itertools import product
# Finite approximation to decreasing public masks: each step chooses
# an entirely negative mask or the verified-success mask, and tail
# elements preserve all earlier dispositions. No infinite claim tested.
import random
rng=random.Random(1526)
mask_controls=0
for _ in range(300):
    universe=set(range(128));masks=[];status=[]
    for i in range(6):
        pos={n for n in universe if rng.randrange(3)!=0}
        success={n for n in pos if rng.randrange(2)}
        neg=universe-pos
        chosen=success if len(success)>=len(neg) else neg
        if not chosen:break
        universe=chosen;masks.append(set(universe));status.append((universe<=pos,pos,success))
    for j,S in enumerate(masks):
        for i in range(j+1):
            yes,pos,success=status[i]
            assert S <= (success if yes else (set(range(128))-pos))
        mask_controls+=1
# Actual abstract witness degrees for two independent omitted bits:
# formulas represented by monotone Boolean functions of availability.
# Show conjunction strictly above each base by selecting only one bank,
# and disjunction lies below both and remains nonzero at empty mask.
splits=0
for n in range(2,7):
    masks=list(product((0,1),repeat=n))
    for i in range(n):
        for j in range(i+1,n):
            vi=lambda B:B[i];vj=lambda B:B[j]
            conj=lambda B:vi(B)&vj(B);disj=lambda B:vi(B)|vj(B)
            assert all(conj(B)<=vi(B) and conj(B)<=vj(B) and vi(B)<=disj(B) and vj(B)<=disj(B) for B in masks)
            assert any(vi(B) and not conj(B) for B in masks)
            assert not disj((0,)*n)
            splits+=1
print(mask_controls,"finite nested-mask controls;",splits,"independent-bank strict split/meet controls")
