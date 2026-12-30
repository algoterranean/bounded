"""Native elapsed-only least-timeout and prefix maximum controls.
Use the actual one-variable stage fixture, not a global D solver."""
from pathlib import Path
P=Path(__file__).resolve().parents[2]/'C3009_C3016/ROOT3015/controls.py'
ns={'__file__':str(P)}
exec(P.read_text().split('arithmetic=0')[0],ns)
elapsed,run,Q,forms=(ns[k] for k in ('elapsed','run','Q','forms'))
def value(F):return sum(int(b)<<i for i,b in enumerate(Q.mark(F)))
K=sorted(forms,key=value);assert len(set(map(value,K)))==len(K)
T=max(elapsed.values())
# For each represented concrete cap in this finite fixture determine
# actual least timed-out raw key by literal bounded native simulation.
favs=[];checks=adv=0
for b in range(T+1):
    timeout=[]
    for F in K:
        s,H=run(F,b)
        bad=s is None
        assert bad==(elapsed[F]>b)
        if bad:timeout.append(F)
        checks+=1
    favs.append(value(timeout[0]) if timeout else None)
# Every remaining least timeout grows monotonically; when running it
# to its own real elapsed, either collection succeeds or least advances.
for b,y in enumerate(favs):
    if y is None:continue
    for c in range(b,T+1):
        z=favs[c]
        if z is not None:assert y<=z
    F=next(F for F in K if value(F)==y);t=elapsed[F];assert t>b
    z=favs[t]
    assert z is None or z>y
    adv+=1
m=0
for i,F in enumerate(K):
    old=m;m=max(m,elapsed[F])
    assert m==max(elapsed[G] for G in K[:i+1])
    assert all(run(G,m)[0] is not None for G in K[:i+1])
    if i:assert old<=m
print('native elapsed-only cap checks',checks,'strict least-timeout advances or collection completion',adv,'literal finite prefix maxima',len(K),'attained overall maximum',T)
