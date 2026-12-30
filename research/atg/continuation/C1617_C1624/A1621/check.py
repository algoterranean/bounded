from itertools import product
from random import Random
rng=Random(1621)
def bits(n):return list(product((0,1),repeat=n))
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
TAG=(((0,1),(0,0)),((0,0),(0,1)))
def pad(x):return raw([TAG[b]for b in x])
def missing(xs,t):
    values=sorted(set(int(''.join(map(str,x)),2)if x else 0 for x in xs))
    i=0
    for j in values:
        if j>i:break
        i+=1
    return tuple((i>>(t-1-j))&1 for j in range(t)) if i<2**t else None
def val(f,w):return all(any(w[j]==p for j,p in cl)for cl in f)
gap=inject=profile=pos=neg=0
for t in range(1,9):
    xs=bits(t)
    assert len({pad(x)for x in xs})==len(xs)
    assert len({len(pad(x))for x in xs})==1
    inject+=len(xs)
    for _ in range(70):
        ls=rng.sample(xs,rng.randrange(0,len(xs)))
        x=missing(ls,t)
        assert x is not None and x not in ls
        assert pad(x)not in {pad(y)for y in ls}
        gap+=1
    assert missing(xs,t) is None
# Full small raw profile tables from actual finite CNF families, including pins.
for m in range(1,6):
    for _ in range(80):
        f=[[(rng.randrange(m),rng.randrange(2))for _ in range(rng.randrange(4))]for _ in range(rng.randrange(6))]
        S=[w for w in bits(m)if val(f,w)]
        T={}
        for pins in product((-1,0,1),repeat=m):
            a=next((w for w in S if all(p<0 or p==b for p,b in zip(pins,w))),None)
            T[pins]=a
        for pins,a in T.items():
            direct=[w for w in bits(m)if val(f,w)and all(p<0 or p==b for p,b in zip(pins,w))]
            assert (a is not None)==bool(direct)
            if a is not None:
                assert a in direct;pos+=1
            else:neg+=1
            profile+=1
fuel=0
for m in range(1,101):
    # bit-length calibrations: (2^m)^K covers all 2^O(m) entries/work.
    p=1<<m
    assert p**2==(1<<(2*m)) and p**3>=3**m
    assert (p*p).bit_length()-1==2*m
    fuel+=1
print('distinct raw padded codes',inject,'lex-gap cases',gap,'pin-profile cases',profile,'positive',pos,'negative',neg,'fuel controls',fuel)
