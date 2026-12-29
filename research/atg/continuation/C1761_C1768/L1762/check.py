import random
rng=random.Random(1762)
controls=active=old=0
for _ in range(30000):
    r=rng.randrange(2,1000)
    calls=[]
    for i in range(rng.randrange(1,25)):
        on=rng.randrange(3)==0
        grade=rng.getrandbits(rng.randrange(1,512))+1
        replacement=rng.randrange(1,r//2+1)
        calls.append((on,grade,replacement))
    j=next((i for i,c in enumerate(calls) if c[0]),None)
    if j is None:
        assert all(not a for a,_,_ in calls);old+=1
    else:
        on,g,k=calls[j]
        assert all(not a for a,_,_ in calls[:j])
        out=g if 2*g<=r else k
        assert 0<out and 2*out<=r
        active+=1
    controls+=1
alias=0
for r in range(2,150):
    for low in range(1,r//2+1):
        for origin in (r,r+1,2*r,2**r):
            assert 2*low<=r<=origin
            assert not (2*origin<=r)
            alias+=1
print(f'{controls} first-active controls ({active} early exits, {old} all-inactive); {alias} alias-grade countercontrols')
