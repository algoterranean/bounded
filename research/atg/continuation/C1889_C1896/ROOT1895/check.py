from itertools import product
from random import Random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import json
rng=Random(1895)
def valid(F,z):
    return all(any(bool(z[abs(l)-1])==(l>0) for l in C) for C in F)
def enc(F):return json.dumps(F,separators=(',',':')).encode()
def generate(F,d,sk,memo):
    W=next((z for z in product((0,1),repeat=d) if valid(F,z)),None)
    if W is not None:return 1,W
    m=enc(F)
    if m not in memo:memo[m]=sk.sign(m)
    return 0,memo[m]
def checked(F,r,pk):
    b,w=r
    if b:return valid(F,w)
    try:
        pk.verify(w,enc(F));return True
    except Exception:return False
def run(Fs,records,start,T,pk):
    s=start
    hist=[]
    for i in range(T):
        k=(s*s+3*i+5)%len(Fs)
        r=records[k]
        assert checked(Fs[k],r,pk)
        b=r[0]; nxt=(s*7 + (19 if not b else 2) + i)%251
        hist.append((s,k,r,nxt));s=nxt
    return hist,s%2
def checkrun(Fs,trace,pk,start,out):
    s=start
    for i,(old,k,r,nxt) in enumerate(trace):
        if old!=s or k!=(s*s+3*i+5)%len(Fs) or not checked(Fs[k],r,pk):return False
        if nxt!=(s*7+(19 if not r[0] else 2)+i)%251:return False
        s=nxt
    return s%2==out
checks=corrupt=signs=queries=0
for _ in range(280):
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    Fs=[tuple(tuple(rng.choice((-1,1))*rng.randrange(1,4) for _ in range(rng.randrange(4)))
              for _ in range(rng.randrange(9))) for j in range(1+rng.randrange(7))]
    memo={};records=[generate(F,3,sk,memo) for F in Fs]
    assert all(checked(F,r,pk) for F,r in zip(Fs,records))
    start=rng.randrange(251);T=1+rng.randrange(30)
    hist,b=run(Fs,records,start,T,pk)
    assert checkrun(Fs,hist,pk,start,b)
    assert not checkrun(Fs,hist,pk,start,1-b)
    j=rng.randrange(len(hist));H=hist.copy()
    old,k,r,nxt=H[j];H[j]=(old,k,r,(nxt+1)%251)
    assert not checkrun(Fs,H,pk,start,b)
    # Alter claimed sign while keeping record type-correct. A real signature
    # on an actually positive base is deliberately never granted.
    fake=(1,(0,0,0)) if not r[0] else (0,bytes(64))
    H=hist.copy();H[j]=(old,k,fake,nxt)
    assert not checkrun(Fs,H,pk,start,b)
    corrupt+=2;checks+=1;signs+=len(memo);queries+=T
print('PASS',checks,'adaptive transcript runs;',queries,'checked actual base queries;',signs,'memo signature issues;',corrupt,'corrupt transcript rejects')
