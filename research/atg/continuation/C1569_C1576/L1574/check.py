import random
rng=random.Random(1574)
# Model each row as a unary scale; class labels are public, positive classes
# hidden but known to finite test oracle. Each positive class has one distinct
# representative witness; transporting copies the class's verifier payload.
steps=variants=late_checks=0
for _ in range(200):
    nscale=12; stages=4; A=10
    masks=set(range(nscale)); todo=[]
    for s in range(stages):
        K=3
        classes=[[rng.randrange(6) for a in range(A)] for n in range(nscale)]
        pos=[]
        for n in range(nscale):
            avail=list(set(classes[n])); rng.shuffle(avail)
            pos.append(set(avail[:rng.randrange(min(K,len(avail))+1)]))
        # Finite analogue maximal k attained on nonempty previous mask.
        k=max(len(pos[n]) for n in masks)
        # Mimic IO search choosing a nonempty subset of genuinely maximal scales.
        good={n for n in masks if len(pos[n])==k}
        selected={rng.choice(sorted(good))}
        if k==0: selected=masks
        bank={n:{c:(c,1) for c in sorted(pos[n])[:k]} for n in selected}
        masks=selected
        todo.append((classes,pos,bank))
        for n in masks:
            for a in range(A):
                for cl,ps,ba in todo:
                    ans=ba[n].get(cl[n][a])
                    assert (ans is not None)==(cl[n][a] in ps[n])
                    if ans is not None: assert ans==(cl[n][a],1)
                    variants+=1
        steps+=1
    # Choose the advice LAST, arbitrarily depending on every bank's contents.
    for n in masks:
        a=sum(len(ba[n]) for _,_,ba in todo)%A
        for cl,ps,ba in todo:
            assert (ba[n].get(cl[n][a]) is not None)==(cl[n][a] in ps[n])
            late_checks+=1
print('nested portfolio steps',steps,'all-advice checks',variants,'late-packed advice checks',late_checks)
# Count exact raw-positive keys can grow even with one witness-equivalent class.
for m in range(1,13):
    raw={('tautological-header',a) for a in range(1<<m)}
    assert len(raw)==1<<m
    assert len({0 for _ in raw})==1
print('unbounded raw distinctness / quotient controls',12)
# Finite calibration of min-neg/max-pos branches; all chosen supports exhaust
# every positive class. Infinite extremal choice is abstracted by selected
# finite scale subset, as above.
controls=0
for _ in range(300):
    K=2
    P=[]
    for n in range(10):
        t=rng.randrange(3,10)
        small=rng.randrange(min(K,t)+1)
        q=small if rng.randrange(2) else t-small
        P.append((set(range(t)),set(rng.sample(range(t),q))))
    lowneg=[len(U-S) for U,S in P if len(U-S)<=K]
    if lowneg:
        k=min(lowneg)
        for U,S in P:
            if len(U-S)==k:
                assert len(S)==len(U)-k
                controls+=1
    else:
        k=max(len(S) for U,S in P)
        assert k<=K
        for U,S in P:
            if len(S)==k: controls+=1
print('bounded-minority exact exhaustion controls',controls)
