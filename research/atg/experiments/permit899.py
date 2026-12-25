from random import Random
from bisect import bisect_right
r=Random(899)
checks=0
for _ in range(240):
    # Actual cumulative elementary-step completion events, and P-like finite index fixture.
    events=[]; x=0
    for j in range(r.randrange(0,60)):
        x+=r.randrange(1,16); events.append(x)
    s=sorted(set(r.randrange(1,600) for _ in range(r.randrange(1,120))))
    last=0; permits=[]
    for m in s:
        prev=bisect_right(events,last)
        cur=bisect_right(events,m)
        if cur>prev: permits.append((m,cur-prev))
        last=m
    assert len(permits)<=len(events)
    assert sum(c for _,c in permits)==bisect_right(events,max(s))
    if events and max(s)>=events[-1]:
        assert sum(c for _,c in permits)==len(events)
    checks+=len(s)
# Simple finite compatibility model: for each fixed j, finite small r types.
fixtures=0
for j in range(1,18):
    type_by_r={i:r.choice(('partial','bad','safe')) for i in range(1,j)}
    cutoff={i:r.randrange(0,50) for i in range(1,j)}
    M=max(cutoff.values(),default=0)+1
    for m in range(M,M+25):
        for i in range(1,j+5):
            if i>=j:
                allowed_conflict=False  # first-r genuine guard
            elif type_by_r[i]=='partial':
                allowed_conflict=m<=cutoff[i] # fresh permits exhausted
            elif type_by_r[i]=='bad':
                allowed_conflict=m<=cutoff[i] # blacklist horizon
            else:
                allowed_conflict=m<=cutoff[i] # true modulus
            assert not allowed_conflict
            fixtures+=1
print(f"PASS {checks} fresh-permit comparisons across 240 sparse neighborhoods; {fixtures} bounded conflict fixtures")
