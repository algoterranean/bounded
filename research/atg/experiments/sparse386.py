"""Finite exact sketched weight and sparse correction controls."""
from random import Random
rng=Random(386)
trials=0; prefixes=0; active_total=0
for trial in range(1800):
    J=rng.randrange(1,35); S=rng.randrange(0,7); B=rng.randrange(0,J+1)
    bits=[rng.randrange(2) for _ in range(S)]
    code=sum(v<<j for j,v in enumerate(bits))
    ls=[rng.randrange(1,17) for _ in range(J)]
    f=[[rng.randrange(n+1) for _ in range(1<<S)] for n in ls]
    baseline=[row[code] for row in f]
    actual=baseline.copy()
    for j in rng.sample(range(J),B):
        possibilities=[a for a in range(ls[j]+1) if a!=actual[j]]
        actual[j]=rng.choice(possibilities)
    slots=[]
    for n,a in zip(ls,actual):
        selected=set(rng.sample(range(n),a))
        slots.append([int(i in selected) for i in range(n)])
    E=[(j,a,d) for j,(n,w,base) in enumerate(zip(ls,actual,baseline))
       for a in range(n+1) for d in range(n+1) if a!=d and w==a and base==d]
    assert len(E)==B and len({j for j,a,d in E})==B
    active_total+=len(E)
    total=0
    for i,slot in enumerate(slots):
        correction=sum(a-d for j,a,d in E if j<i)
        prefbase=sum(baseline[:i])
        for p in range(len(slot)+1):
            got=prefbase+correction+sum(slot[:p])
            expected=total+sum(slot[:p])
            assert got==expected and got%2==expected%2
            prefixes+=1
        total+=sum(slot)
    assert sum(baseline)+sum(a-d for _,a,d in E)==total
    trials+=1
print("PI190 sparse sketch controls",trials,"prefixes",prefixes,"active deviations",active_total)
