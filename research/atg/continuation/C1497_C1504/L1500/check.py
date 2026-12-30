from random import Random
from itertools import product
rng=Random(1500)
# Bookkeeping only: finite external requests, each stage retains prefixes, first
# absent positive coordinate can be found while record count < width-1. Does not
# establish computational hardness/nonstandard union, which is the theorem premise.
book=0;cover=0;bounds=0
for m in range(3,80):
    transcript=[];prefixes=[tuple(transcript)];tokens=[rng.getrandbits(96) for _ in range(m)]
    for k in range(2*m):
        old=prefixes[rng.randrange(len(prefixes))]
        # Explicit adaptive index function of prior revealed metadata.
        j=1+(sum(v for i,v in old)+k)%(m-1)
        if j not in dict(transcript):transcript.append((j,tokens[j]))
        prefixes.append(tuple(transcript))
        assert all(tuple(transcript)[:len(t)]==t for t in prefixes)
        assert 0 not in dict(transcript) and len(transcript)<=k+1
        omitted=[j for j in range(1,m) if j not in dict(transcript)]
        if len(transcript)<m-1:
            assert omitted and omitted[0] not in dict(transcript);book+=1
    # In a finite standard simulation all requested eventually really fit a bank.
    for j in range(1,m):
        if j not in dict(transcript):transcript.append((j,tokens[j]))
    assert [dict(transcript)[i] for i in range(1,m)]==tokens[1:];cover+=1
    for d in (1,2,4,8,16):
        B=(m+2)**d
        assert B.bit_length()<=1+d*(m+2).bit_length();bounds+=1
# Actual Boolean self-reduction with explicit bank of verdict/certificate data.
# Abstract exhaustive SAT oracle used here for finite controls, not native trace simulation.
def val(F,a):return all(any(a[j]==b for j,b in clause) for clause in F)
def dec(F,v):
    return next((a for a in product((False,True),repeat=v) if val(F,a)),None)
def run(F,v):
    G=tuple(F);a=dec(G,v);bank=[(G,a)]
    if a is None:return None,bank
    pref=[]
    for j in range(v):
        G0=G+(((j,False),),);G1=G+(((j,True),),)
        a0,a1=dec(G0,v),dec(G1,v);bank.extend(((G0,a0),(G1,a1)))
        assert a0 is not None or a1 is not None  # open verdict persistence
        bit=(a0 is None);pref.append(bit); G=G1 if bit else G0
    assert val(F,pref);return tuple(pref),bank
sc=0;records=0
for _ in range(500):
    v=rng.randrange(1,6);F=tuple(tuple((rng.randrange(v),bool(rng.randrange(2))) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,8)))
    ans,bank=run(F,v)
    assert (ans is not None)==(dec(F,v) is not None)
    assert len(bank)<=2*v+1
    for G,a in bank:
        assert a is None if dec(G,v) is None else a is not None and val(G,a)
        records+=1
    sc+=1
print(book,'finite omitted-index/prefix transcript controls;',cover,'finite completed bank controls;',bounds,'numeric clock bit bounds')
print(sc,'explicit self-reduction controls;',records,'bank entries validated')
