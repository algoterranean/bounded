"""Replay the actual finite native NDTM fixture and check parameter-loader
prefixes plus layered safe-reader scope. No full EF or model mechanization."""
from pathlib import Path
import runpy,random
runpy.run_path(str(Path(__file__).resolve().parents[2]/'C1689_C1696'/'D1692'/'AcceptTrace.py'))
rng=random.Random(1926)
S=dict(loader_fixtures=0,loader_steps=0,tamper_rejects=0,scope_checks=0,local_covers=0,global_counterexamples=0)
# Explicit fixed row format for deterministic literal loader: state i
# writes parameter bit and advances one position; final state enters core.
# The loader table itself is actual code data, not an implicit parameter.
def compiled(bits):
    m=len(bits)
    return tuple((i,i+1,b,1) for i,b in enumerate(bits))+((m,m+1,0,0),)
def trace(rows):
    state=head=0;word=[];T=[(state,head,())]
    while state<len(rows):
        s,d,b,m=rows[state];assert s==state
        if m:
            assert head==len(word);word.append(b);head+=1
        state=d;T.append((state,head,tuple(word)))
    return T
def check(rows,T):
    if T[0]!=(0,0,()) or len(T)!=len(rows)+1:return False
    for i,(s,d,b,m) in enumerate(rows):
        st,h,w=T[i]
        if s!=st or d!=s+1:return False
        if m and h!=len(w):return False
        expected=(d,h+m,w+(b,) if m else w)
        if T[i+1]!=expected:return False
    return T[-1][2]
for n in (0,1,2,7,32,101):
    for _ in range(4):
        b=tuple(rng.randrange(2) for _ in range(n));rows=compiled(b);T=trace(rows)
        assert check(rows,T)==b;S['loader_fixtures']+=1;S['loader_steps']+=len(rows)
        for i in range(1,len(T)):
            bad=T[:];st,h,w=bad[i];bad[i]=(st+1,h,w)
            assert check(rows,bad) is False;S['tamper_rejects']+=1
# Finite logical diagnostic for tower quantifier scope: e_i proves precisely
# old stage's raw negative keys. All safe globally, every finite earlier stage
# covered, no e_i covers later added keys. Not an actual arithmetic model.
for n in range(2,30):
    covers=lambda e,f:0<=f<=e<n
    assert all(any(covers(e,f) for e in range(n-1)) for f in range(n-1))
    # Each available code only covers its earlier domain; one extra key at n-1
    # not covered by any earlier code. Finite last stage would of course cover all.
    for e in range(n-1):
        assert not covers(e,n-1);S['scope_checks']+=1
        assert all(covers(e,f) for f in range(e+1));S['local_covers']+=1
    assert not any(all(covers(e,f) for f in range(n)) for e in range(n-1))
    S['global_counterexamples']+=1
print(S)
