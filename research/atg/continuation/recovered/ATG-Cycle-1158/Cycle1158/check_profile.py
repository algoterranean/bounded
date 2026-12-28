from random import Random
from math import log, exp
R=Random(1158)
profiles=0
# Toy proof-profile tables: record s, shortest A/B proof (None for non-taut).
for _ in range(400):
    rows=[(R.randrange(1,40),R.choice([None,*range(1,100)]),R.choice([None,*range(1,100)])) for _ in range(30)]
    rows=[(s,a,b) for s,a,b in rows if a is not None or b is not None]
    for s in range(1,42):
        d=max([0]+[min(q for q in (a,b) if q is not None) for z,a,b in rows if z<=s])
        for t in (0,1,7,19,50,100):
            assert (d>t)==any(z<=s and (a is None or a>t) and (b is None or b>t) for z,a,b in rows)
            profiles+=1
# Abstract threshold stepping with randomly generated monotone FDP profiles.
budget=0
def F(x):return (x+(x+2)**3+2)**2
for r in range(1,6):
    for n in range(2,12):
        thresholds=[n*n]
        for _ in range(r): thresholds.append(F(thresholds[-1]))
        for j in range(r):
            d=(thresholds[j]+2)**3
            assert d<thresholds[j+1]
            budget+=1
# Stretched double-log class: work on x=log log n, mapping upper estimates
# x -> (x+const)^c. Log-scale symbolic bound, not a numerical limit test.
growth=0
for degree in range(1,9):
    for rounds in range(1,9):
        for _ in range(10):
            x=R.randrange(2,50)
            # If y <= (x+2)^e, then (y+2)^degree <= (x+2)^(degree*(e+1)).
            e=1
            for step in range(rounds): e=degree*(e+1)
            y=x
            # Check with log logs to avoid huge integer powers.
            # log(y+2) <= log(2)+log(y) for y>=2.
            Ly=log(y)
            for step in range(rounds): Ly=degree*(Ly+log(2))
            assert Ly<=e*log(x+2)+1e-8
            growth+=1
print(f"profile threshold controls: {profiles}; backward budget controls: {budget}; growth envelope controls: {growth}")
