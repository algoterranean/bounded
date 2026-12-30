"""Toy relative-circuit descent controls; real exact-message Ed25519 issuance.
Terminal signature fixture is supplied by harness; not a forged real signature,
full syntax checker, or cryptographic security simulation."""
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from random import Random
r=Random(1738)
p0=b'P0-fixed-positive'
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
# Fixture for the logically certified terminal J output. Not queried by
# the descent attacker; the harness provides this actual test value.
terminal=sk.sign(p0)
issued=[];cache={}
def query(F,c):
    assert F!=p0
    if (F,c) not in cache:
        cache[F,c]=sk.sign(F);issued.append((F,c,cache[F,c]))
    return cache[F,c]
def descend(nodes,start):
    steps=0;cur=start;initial=nodes[cur]['size']
    while True:
        N=nodes[cur];steps+=1
        assert steps+N['size']<=initial+1
        for F,d,w in N['gates']:
            assert w<N['size']
            if F==p0:
                assert nodes[d]['size']<=w
                cur=d;break
            s=query(F,d.to_bytes(4,'big'));pk.verify(s,F)
        else:
            pk.verify(terminal,p0)
            return steps
def valid(nodes):
    for N in nodes:
        for F,d,w in N['gates']:
            if w>=N['size']:return False
            if F==p0 and nodes[d]['size']>w:return False
    return True
total=reject=0
for ln in range(1,61):
    nodes=[]
    for i in range(ln):
        size=10+10*i
        gates=[(b'nonforbidden'+bytes([i]),i,size-1)]
        if i:gates.append((p0,i-1,size-1))
        nodes.append(dict(size=size,gates=gates))
    assert valid(nodes)
    total+=descend(nodes,ln-1)
    bad=[dict(size=N['size'],gates=N['gates'][:]) for N in nodes]
    bad[-1]['gates'].append((p0,ln-1,bad[-1]['size']))
    assert not valid(bad);reject+=1
# Actual transcript retrieval even when matching query is many slots into log.
matches=0
for F,c,s in issued:
    pk.verify(s,F)
    hit=next((x for x in issued if x[0]==F),None)
    assert hit and hit[1]==c;matches+=1
assert all(F!=p0 for F,_,_ in issued)
print('strict descent steps',total,'cyclic/width rejects',reject,
      'actual ordinary nonforbidden signing queries',len(issued),'issuing proof log matches',matches)
