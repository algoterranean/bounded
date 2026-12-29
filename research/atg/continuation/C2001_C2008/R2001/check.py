from itertools import product
import random
rng=random.Random(2001)
def words(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in cl) for cl in F)
def enc(n,k):
    # finite proxy for first-level T padding; exact integer high-bit framing
    L=(n+2).bit_length()**k+2
    return (1<<L)+n
def dec(m,k):
    L=m.bit_length()-1;n=m-(1<<L)
    return n if enc(n,k)==m else None
pad=nonimages=0
for n in range(1,101):
    for k in (1,2,3):
        m=enc(n,k);assert dec(m,k)==n;pad+=1
        if dec(m+1,k) is None:nonimages+=1
# Toy negative proof checker: actual full finite truth table, no claim on proof lengths.
def negative(F,n,c):
    return c==words(n) and not any(val(F,w) for w in c)
def find(F,n,limit):
    W=words(n)
    for w in W[:limit]:
        if val(F,w):return ("yes",w)
    if limit>=len(W) and negative(F,n,W):return ("no",W)
    return None
positives=negatives=checks=bounded=0
for _ in range(150):
    n=rng.randint(1,7);F=[tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,4))) for _ in range(rng.randint(1,12))]
    a=find(F,n,2**n);checks+=2**n
    assert a is not None
    if a[0]=="yes":positives+=1;assert val(F,a[1])
    else:negatives+=1;assert negative(F,n,a[1])
    for l in [1,2**n]:
        z=find(F,n,l);bounded+=1
        if z is not None:
            assert (val(F,z[1]) if z[0]=="yes" else negative(F,n,z[1]))
# Finite nested masks of verified signed outcomes.
S=set(range(100));nest=0
for _ in range(4):
    old=S.copy();S={i for i in S if i%(_+2)!=0}
    assert S<=old;nest+=1
print(f'{pad} exact padding roundtrips; {nonimages} adjacent nonimage rejections')
print(f'{positives} actual positive witnesses; {negatives} actual negative truth-table proofs; {checks} exhaustive finite assignments; {bounded} bounded candidate checks')
print(f'{nest} mask persistence checks; toy finite controls only, not asymptotic proof-size or IO retrieval.')
