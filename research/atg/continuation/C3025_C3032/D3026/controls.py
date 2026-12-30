"""Native finite fixture for extension cap and all-ones length comparison."""
from pathlib import Path
P=Path(__file__).resolve().parents[2]/'C3009_C3016/ROOT3015/controls.py'
ns={'__file__':str(P)}
exec(P.read_text().split('arithmetic=0')[0],ns)
elapsed,run,Q,forms=(ns[k] for k in ('elapsed','run','Q','forms'))
T=max(elapsed.values())
# Toy larger explicit unary word, not a real nonstandard extension.
Y=(1,)*(T+1)
assert len(Y)>T
checks=0
for F,w in ns['positive'].items():
    s,H=run(F,len(Y))
    assert s==(w is not None) and len(H)-1==elapsed[F]
    for supplied in ((),(False,),(True,)):
        packet=Q.build(ns['E'],F,H,ns['d'],w if s else None)
        ok=Q.check_q(ns['E'],Q.mark(F),Q.mark([1]*ns['d']),Q.mark(supplied),packet,ns['parsed'])
        assert ok==(s or not ns['N'].raw_verify(F,supplied))
        checks+=1
# All-ones numeric word of explicit old length bounds every number
# of less/equal bitlength. This is the true-open maxWord identity.
pairs=dom=0
for x in range(256):
    top=(1<<x.bit_length())-1
    assert top>=x
    for y in range(256):
        if y.bit_length()<=x.bit_length():assert y<=top;pairs+=1
        if y>top:assert y.bit_length()>x.bit_length();dom+=1
print('old-window actual Q checks with larger supplied cap',checks,'old max elapsed',T,'larger cap',len(Y),'all-ones bound pairs',pairs,'strict length-domination pairs',dom)
