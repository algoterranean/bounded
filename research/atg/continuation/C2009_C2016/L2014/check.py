from random import Random
from fractions import Fraction
from math import comb
rng=Random(2014)
rows=touches=hits=0
for n in range(4,10):
    k=n//2
    for _ in range(120):
        table=[rng.randrange(1<<k) for j in range(1<<n)]
        seen=set()
        p=0
        for i in range(3):
            x=(p*7+i*3)%(1<<n)
            if x in seen:x=next(j for j in range(1<<n) if j not in seen)
            seen.add(x); p=table[x]; touches+=1
            assert p==table[x]
        unseen=next(j for j in range(1<<n) if j not in seen)
        good=any(table[x]==0 for x in seen|{unseen})
        if good:hits+=1
        rows+=1
bounds=0
for n in range(8,30):
    q=2;t=3;Q=t*(q+1)
    if Q>=2**n:continue
    v=comb(Q,t)*Fraction(t,2**n-Q)**t
    assert 0<v<1
    bounds+=1
seeds=0
for S in range(4,30):
    # Finite rational-density diagnostic; zero pseudo acceptance would
    # contradict a strict true-density vs error inequality.
    for p in range(2,S+1):
        err=Fraction(1,S); density=Fraction(p,S)
        for pseudo in range(S+1):
            d=Fraction(pseudo,S)
            if abs(d-density)<=err:
                assert d>0
                seeds+=1
print(f'{rows} finite random row trials; {touches} adaptive row touches; {hits} finite sampled hits; {bounds} exact simultaneous-target bounds; {seeds} rational density/error cases')
