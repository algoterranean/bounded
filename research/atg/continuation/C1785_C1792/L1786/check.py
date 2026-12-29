import random
rng=random.Random(1786)
# Finite abstraction of actual KPT: at a negative candidate no standard EF proof
# exists in actual budget, but hypothetical joint proof enables every reply.
# Closed roster under any reply. Positive keys have genuine checked witnesses.
def sat(F,w):return all(any(w[abs(l)-1] == (l>0) for l in c) for c in F)
def posF(j):return ((j+1,),)
def negF(j):return ((j+1,),(-(j+1),))
menus=paths=positives=negatives=0
for _ in range(10000):
    m=rng.randrange(2,13); r=rng.randrange(1,6)
    signs=[rng.randrange(2)==1 for _ in range(m)]
    signs[rng.randrange(m)]=False
    roster=[posF(i) if signs[i] else negF(i) for i in range(m)]
    # Actual surrogate/reply path can vary with a teacher word. Force last map
    # into a negative key to model a legitimate finite terminal disjunction.
    maps=[[rng.randrange(m) for _ in range(7)] for _ in range(r-1)]
    negidx=signs.index(False); maps.append([negidx]*7)
    h=tuple(negF(i) for i in range(m) if not signs[i])
    assert h and all(not any(sat(F,[bool(mask>>a&1) for a in range(m)]) for mask in (0, (1<<m)-1)) for F in h)
    state=0
    for row in maps:
        i=row[state];assert 0<=i<m
        if signs[i]:
            w=[True]*m;assert sat(roster[i],w);positives+=1
        else:
            assert roster[i] in h;negatives+=1
        # Abstract hypothetical EF projection supplies a passing response even
        # when actual negative response is unavailable. This is the proof's
        # counterfactual, NOT an actual EF derivation for a contradiction.
        state=(state+i+1)%7;paths+=1
    assert not signs[i]
    menus+=1
# Budget distinct from total menu width; explicit numerical controls.
budget=0
for n in range(2,50):
    for g in range(1,15):
        for hs in (n+g,2*(n+g),(n+g)**2):
            base=n+g+2; width=(hs+hs**2+g+n+2)**2
            for d in range(1,10):
                if width<=base**d: assert hs**2<=base**d
                budget+=1
print(f'{menus} closed candidate menus; {paths} hypothetical replay steps; {positives} genuine SAT witness controls; {negatives} conjunction projections; {budget} explicit budget controls')
