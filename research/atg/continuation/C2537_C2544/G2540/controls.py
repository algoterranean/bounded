from itertools import product
from random import Random
R=Random(2540)
def encode(F):
    return ''.join('000'+''.join(('010' if s else '011')+'100'*(i+1)+'101' for i,s in c)+'001' for c in F)+'1'
def width(F):
    return max([i+1 for c in F for i,s in c]+[0])
def verify(F,w):
    return len(w)==width(F) and all(any(w[i]==s for i,s in c) for c in F)
checks=0
for _ in range(128):
    F=[[(R.randrange(5),R.randrange(2)) for _ in range(R.randrange(4))] for _ in range(R.randrange(5))]
    n=len(encode(F))
    for t in range(6):
        P=F*(t+1)
        assert width(P)==width(F)
        assert len(encode(P))==(t+1)*n-t
        for w in product((0,1),repeat=width(F)):
            assert verify(P,w)==verify(F,w)
            checks+=1
print("Actual marked padding witness checks:",checks)
checks=0
for _ in range(192):
    F=[[(R.randrange(4),R.randrange(2)) for _ in range(R.randrange(4))] for _ in range(R.randrange(4))]
    T=3; a=3
    # arbitrary output words, some candidates planted with legal witness
    outs={(t,e,d):tuple(R.randrange(2) for _ in range(R.randrange(6))) for t in range(T+1) for e in range(a+1) for d in range(1,a+1)}
    if R.randrange(2)==0 and width(F)<6:
        for w in product((0,1),repeat=width(F)):
            if verify(F,w):
                outs[(R.randrange(T+1),R.randrange(a+1),R.randrange(1,a+1))]=w
                break
    actual=any(verify(F,w) for w in outs.values())
    exact=any(verify(F*(t+1),w) for (t,e,d),w in outs.items())
    assert actual==exact
    if actual: assert any(verify(F,w) for w in product((0,1),repeat=width(F)))
    checks+=len(outs)
print("Arbitrary local menu output soundness/coverage checks:",checks)
checks=0
for n in range(20):
  for a in range(1,11):
    B=n+2
    for t in (0,1,B**a//2,B**a):
      m=(t+1)*n
      assert m+2<=B**(a+2)
      for d in (1,a):
        assert (m+2)**d<=B**(a*(a+2))
        checks+=1
    assert (B**a+1)*(2**a+1)*a<=B**(3*a+2)
    checks+=1
print("Paid bit-menu arithmetic checks:",checks)
