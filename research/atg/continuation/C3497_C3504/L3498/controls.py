"""Pure finite arithmetic controls for marked candidate enumeration and historical raw predicate."""
from itertools import product
from pathlib import Path
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
from native_wrapper1130 import raw_verify,encode_formula

def width(x):return x.bit_length()-1
def bits(x):return tuple((x>>i)&1 for i in range(width(x)))
def marked(w):return (1<<len(w))+sum(b<<i for i,b in enumerate(w))
def roster(n):return [marked(tuple((a>>i)&1 for i in range(w))) for w in range(n+1) for a in range(1<<w)]
cases=normal=growth=exhaust=stage=0
for n in range(13):
    bound=1<<(n+1);xs=roster(n)
    assert xs==list(range(1,bound))
    for x in xs:
        w=width(x);a=x-(1<<w)
        assert 0<=a<1<<w
        b=bits(x)
        if all(b):
            assert x+1==1<<(w+1)
            if w==n:
                assert x+1==bound;exhaust+=1
            else:
                assert width(x+1)==w+1 and not any(bits(x+1));growth+=1
        else:
            p=b.index(0);b1=bits(x+1)
            assert width(x+1)==w and b1[:p]==(0,)*p and b1[p]==1 and b1[p+1:]==b[p+1:]
            normal+=1
        cases+=1
    for s in {0,1,bound//2,bound-2,bound-1,bound,bound+3}:
        assert xs[:s]==[x for x in xs if x<=s]
        assert (len(xs[:s])==len(xs))==(s>=bound-1);stage+=1
print("marked width-first ordinal enumeration",cases,"candidates",normal,"increment",growth,"grow",exhaust,"final cutoff",stage,"stage checks")
raw=valid=least=queries=0
for n in range(8):
    xs=roster(n)
    for F in product(range(2),repeat=n):
        hits=[x for x in xs if raw_verify(F,bits(x))]
        queries+=len(xs);raw+=1
        for w in product(range(2),repeat=n+1):
            assert not raw_verify(F,w)
        if hits:
            z=hits[0]
            assert all(width(z)<=width(y) for y in hits)
            assert all(z-(1<<width(z))<=y-(1<<width(y)) for y in hits if width(y)==width(z))
            assert not any(raw_verify(F,bits(x)) for x in xs[:z-1])
            for s in [0,z-1,z,z+1,len(xs)]:
                assert any(raw_verify(F,bits(x)) for x in xs[:s])==(z<=s);least+=1
            valid+=1
rng=random.Random(3498)
for _ in range(1000):
    maxname=rng.randrange(6)
    C=[[(rng.randrange(maxname+1),rng.randrange(2)) for _ in range(rng.randrange(5))]for _ in range(rng.randrange(8))]
    F=encode_formula(C);xs=roster(maxname+3)
    hits=[x for x in xs if raw_verify(F,bits(x))];queries+=len(xs);raw+=1
    assert all(width(x)<=len(F) for x in hits)
    if hits:
        z=hits[0];valid+=1
        for s in (z-1,z,z+1):
            assert any(raw_verify(F,bits(x)) for x in xs[:s])==(z<=s);least+=1
print("historical raw predicate",raw,"formulas",queries,"candidate checks",valid,"with witness",least,"least-stage checks")
