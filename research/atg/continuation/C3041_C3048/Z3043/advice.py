"""Historical marked ConePack sparse-query advice fixture.
Not a priority construction, cryptographic experiment, or asymptotic claim."""
import itertools,random

def enc(ws):
    z=(1,)
    for w in reversed(ws):
        z=(1,)*len(w)+(0,)+tuple(w)+z+(1,)
    return z
def dec(w):
    items=[]
    while w!=(1,):
        if not w or not w[-1]:return None
        raw=w[:-1]
        try:n=raw.index(0)
        except ValueError:return None
        raw=raw[n+1:]
        if n>len(raw):return None
        items.append(raw[:n]);w=raw[n:]
    return items

rng=random.Random(3043)
S=set()
for m in range(1,15):
    z=tuple(rng.getrandbits(1) for _ in range(m))
    S.add((0,)+z)
    # one plant at length m; prefix contains injective unary stage/index tags
    for j,b in enumerate(z,1):
        if b:S.add((1,)+(1,)*m+(0,)+(1,)*j+(0,))
counts=queries=adaptive=0;maxbits=0
for cap in range(1,14):
    rows=sorted(w for w in S if len(w)<=cap)
    w=enc(rows)
    assert dec(w)==rows
    assert len(rows)<=cap+cap*(cap+1)//2
    assert len(w)==2*sum(map(len,rows))+2*len(rows)+1
    maxbits=max(maxbits,len(w))
    for n in range(cap+1):
        for q in itertools.product((0,1),repeat=n):
            assert (q in S)==(q in dec(w))
            queries+=1
    # actual adaptive length-limited B-permutation and sparse membership calls
    n=max(1,min(cap-1,5));N=1<<n
    B=list(range(N));rng.shuffle(B)
    def word(k):return tuple((k>>j)&1 for j in range(n))
    def run(target,answer):
        t=target;seen=[]
        for r in range(7):
            q=(0,)+word(t) if cap>n else (0,)
            b=answer(q);seen.append((t,q,b))
            t=B[(t+int(b)+r)%N]
        return t,seen
    for y in range(N):
        assert run(y,lambda q:q in S)==run(y,lambda q:q in dec(w))
        adaptive+=1
    counts+=1
print("physical packed advice budgets",counts,"exact sparse queries",queries,
      "adaptive permutation/background traces",adaptive,"max packed advice bits",maxbits)
