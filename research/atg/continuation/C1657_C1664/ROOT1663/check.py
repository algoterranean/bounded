"""Finite actual clause/polarity guard semantics; abstract physical-record fixture."""
import random,itertools
rng=random.Random(1663)
def val(C,a):return all(any(a[abs(l)-1]==(l>0) for l in c) for c in C)
W=list(itertools.product((0,1),repeat=2))
Fs=[[[1]], [[-1]], [[1],[-1]], [[2],[-2]], [[1,-1]], [[]], []]
def replies(idx,submitted,signs):
    if signs[idx]:
        return [w for w in W if val(Fs[idx],w)]
    return [None] if not val(Fs[idx],submitted) else []
fixtures=guards=prefixes=bad=0
for _ in range(1800):
    signs=[rng.randrange(2) for F in Fs]
    F1=rng.randrange(len(Fs));w1=rng.choice(W)
    step={v:(rng.randrange(len(Fs)),rng.choice(W)) for v in W+[None]}
    R1=replies(F1,w1,signs)
    full=any(bool(replies(*step[v],signs)) for v in R1)
    if full:continue
    for fi in range(len(Fs)):
        g=[v for v in R1 if step[v][0]==fi and not val(Fs[fi],step[v][1])]
        if g:
            assert not any(val(Fs[fi],w) for w in W)
            guards+=1;prefixes+=len(g)
        if fi==F1:
            cond=all(v in R1 and bool(replies(*step[v],signs)) for v in W if val(Fs[fi],v))
            if cond:
                assert not any(val(Fs[fi],w) for w in W)
                bad+=1
    fixtures+=1
print(f"{fixtures} genuinely no-all-pass finite raw-Q-sign fixtures; {guards} terminal existence guards with {prefixes} successful prefixes; {bad} conditional suffix guards, each actual UNSAT.")
