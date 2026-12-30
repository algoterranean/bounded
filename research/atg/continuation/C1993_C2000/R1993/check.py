from itertools import product
import random,json
rng=random.Random(1993)
def words(n):return list(product((0,1),repeat=n))
def val(F,w): return all(any(bool(w[abs(x)-1])==(x>0) for x in cl) for cl in F)
def proof(F,n):return ["no",[list(x) for x in words(n)]]  # full truth-table refutation
def answer(F,n):
    for w in words(n):
        if val(F,w):return ["yes",list(w)]
    return proof(F,n)
def check(F,n,a):
    if a[0]=="yes":return len(a[1])==n and val(F,a[1])
    return a[0]=="no" and [tuple(x) for x in a[1]]==words(n) and not any(val(F,x) for x in a[1])
def encode(a):return json.dumps(a,separators=(',',':')).encode()
def checkpack(R,encoded):
    try:
        a=json.loads(encoded)
        return len(a)==len(R) and all(check(F,n,v) for (F,n),v in zip(R,a))
    except (ValueError,TypeError,IndexError):return False
rosters=entries=roots=checks=negative=positive=0
for _ in range(60):
    R=[]
    for i in range(rng.randint(1,4)):
        n=rng.randint(1,4)
        F=[tuple(rng.choice((-1,1))*rng.randint(1,n) for j in range(rng.randint(1,3))) for k in range(rng.randint(1,8))]
        R.append((F,n))
    a=[answer(F,n) for F,n in R]
    positive+=sum(x[0]=="yes" for x in a);negative+=sum(x[0]=="no" for x in a)
    enc=encode(a)
    # Toy decoder table: fixed full candidate bytes; special output is independently framed proof pack.
    N=2**rng.randint(3,6);p=rng.randrange(N//2)
    G=[rng.randbytes(len(enc)) for j in range(N)];G[p]=enc
    found=None
    for j in range(N//2):
        checks+=1
        if checkpack(R,G[j]):found=j;break
    assert found is not None and checkpack(R,G[found])
    for (F,n),v in zip(R,json.loads(G[found])):
        assert check(F,n,v)
    roots+=N;entries+=len(R);rosters+=1
print(f'{rosters} toy rosters, {entries} checked answers ({positive} positive, {negative} negative); {roots} decoded root entries, {checks} early lookup checks')
# Exact conditional frozen range counts (not cryptographic nonce simulation).
range_checks=prefix_checks=fresh=0
for n in range(1,6):
    N=1<<n;L=1<<(2*n)
    for _ in range(30):
        G=[rng.randrange(L) for i in range(N)]
        assert len(set(G))<=N;range_checks+=1
        for k in [1,N//2,N]:
            assert len(set(G[:k]))<=k;prefix_checks+=1
        msgs=[rng.randbytes(rng.randrange(1,30)) for i in range(rng.randint(1,10))]
        M=max(map(len,msgs));new=bytes(M+1)
        assert new not in msgs;fresh+=1
print(f'{range_checks} full finite range bounds; {prefix_checks} early-prefix counts; {fresh} longer-fresh-message checks')
print('Toy decoder and truth-table proof checker only; no claimed standard finite AP feasibility or EUF proof.')
