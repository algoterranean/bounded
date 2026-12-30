from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import random,json
rng=random.Random(1905)
def raw(f):return json.dumps(f,separators=(',',':')).encode()
def bits(b):return tuple((byte>>j)&1 for byte in b for j in range(7,-1,-1))
def words(n):return tuple(product((0,1),repeat=n))
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def le(x,y):return all(a<=b for a,b in zip(x,y))
# Every nonconstant monotone condition on 3 pending genuinely contradictory raws.
r=3;ws=words(r);Fs=[((1,),(-1,))+tuple((1,-1) for _ in range(i)) for i in range(r)]
assert len(set(map(raw,Fs)))==r
assert all(not any(val(F,w) for w in words(1)) for F in Fs)
conditions=branches=debt=signs=projection=0
for truth in words(1<<r):
    C=dict(zip(ws,truth))
    if C[ws[0]] or not C[ws[-1]]:continue
    if any(C[x]>C[y] for x in ws for y in ws if le(x,y)):continue
    conditions+=1
    sk=Ed25519PrivateKey.generate();pk=sk.public_key();tokens=[sk.sign(raw(F)) for F in Fs]
    # Diagnostic exact record-bit verifier over genuine signer output, not full Ed25519 Cook verification.
    B=[]
    for s in ws:
        if not C[s]:B.append(tuple(i+1 for i,b in enumerate(s) if not b))
    for i,tok in enumerate(tokens):
        for j,b in enumerate(bits(tok)):
            v=r+512*i+j+1
            B.append((-(i+1),v if b else -v));B.append((i+1,-v))
    B=tuple(B);assert raw(B) not in map(raw,Fs)
    btoken=sk.sign(raw(B));pk.verify(btoken,raw(B));signs+=1
    for S in ws:
        if C[S]:
            debt+=1
            # genuine joint demand bytes give actual blocker satisfying witness
            z=S+tuple(b for i in range(r) for b in (bits(tokens[i]) if S[i] else (0,)*512))
            assert val(B,z)
            for i in range(r):
                if S[i]:
                    b=bytes(sum(z[r+512*i+8*k+j]<<(7-j) for j in range(8)) for k in range(64))
                    pk.verify(b,raw(Fs[i]));projection+=1
        else:
            branches+=1
            # Any witness restricted to available subset S has selector y<=S, impossible.
            for y in ws:
                if le(y,S):
                    z=y+tuple(b for i in range(r) for b in (bits(tokens[i]) if y[i] else (0,)*512))
                    assert not val(B,z)
            for i in range(r):
                if S[i]:pk.verify(tokens[i],raw(Fs[i]));signs+=1
# Witness-entropy ranking independent from chronological issuance size order.
ranktests=edges=noncechoices=matches=0
for _ in range(80):
    m=[rng.randint(1,4) for _ in range(5)];h=4
    adj=[]
    for i in range(len(m)):
        for j in range(len(m)):
            if j<i:
                if m[j]<=m[i]:adj.append((i,j))
            elif m[j]<m[i]:adj.append((i,j))
            else:
                L=m[j]+h;outputs={rng.randrange(1<<L) for _ in range(1<<m[i])}
                assert len(outputs)*(1<<h)<=1<<L
                noncechoices+=1<<L;matches+=len(outputs)
    for i,j in adj:assert (m[j],j)<(m[i],i)
    # Explicit transitive closure cannot have a cycle.
    reachable=set(adj)
    for _ in range(len(m)):
        reachable|={(i,l) for i,j in list(reachable) for k,l in list(reachable) if j==k}
    assert all(i!=j for i,j in reachable)
    edges+=len(adj);ranktests+=1
print(f'{conditions} monotone joint-blocker conditions, {branches} compatible subsets, {debt} blocked subsets, {projection} actual projected signed records, {signs} Ed25519 verifications')
print(f'{ranktests} dynamic ranked schedules, {edges} residual edges, {noncechoices} exact nonce possibilities, {matches} frozen guesses')
print('Diagnostic bounded record-bit CNF tests known genuine signature bytes; actual full FP verifier Cook compilation and nonstandard crypto reductions are paper-level proof.')
