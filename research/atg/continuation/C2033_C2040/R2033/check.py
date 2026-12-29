from itertools import product,combinations
from math import gcd
import random,json
rng=random.Random(2033)
def words(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(bool(w[abs(i)-1])==(i>0) for i in cl) for cl in F)
def key(F):return json.dumps(F,separators=(',',':')).encode()
def witness(F,n):return next((w for w in words(n) if val(F,w)),None)
tests=steps=bitsSeen=repeats=osc=0
for _ in range(100):
    n=3;r=rng.randint(3,7)
    pool=[]
    for j in range(12):
        pool.append(tuple(tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,3))) for z in range(rng.randint(1,5))))
    salts=[rng.randrange(1000) for _ in range(r)]
    table={};seen=set();last=None
    while True:
        bits=[];sem=[];keys=[];bad=None
        for i in range(r):
            # Nonmonotone private observation from full table and prior synthetic history.
            bit=(len(table)+sum(sum(w) for w in table.values())+sum(sum(x) for x in sem if x is not None)+salts[i])%2
            bits.append(bool(bit))
            j=(salts[i]+bit+sum((t+1)*(sum(w)+2) for t,w in enumerate(sem) if w is not None))%len(pool)
            if i%3==2:j=salts[0]%len(pool)
            F=pool[j];k=key(F);keys.append(k)
            w=table.get(k);sem.append(w);bits.append(w is not None)
            if w is not None:assert val(F,w)
            else:
                candidate=witness(F,n)
                if candidate is not None and bad is None and (i%3!=0):bad=(k,candidate,i)
        transcript=tuple(bits)
        assert transcript not in seen
        if last is not None:osc+=transcript<last
        last=transcript;bitsSeen+=len(bits)
        if bad is None:break
        seen.add(transcript)
        k,w,i=bad;assert k not in table
        repeats+=keys.index(k)<i
        table[k]=w;steps+=1
    assert len(seen)<2**(2*r)
    tests+=1
print(f'{tests} Boolean-source tests, {steps} new upgrades, {repeats} earlier repeated keys, {osc} lex-decreasing (nonmonotone) transcripts, {bitsSeen} observed bits')
# Exact rank/saturation index for 2D integer rows: gcd of maximal nonzero minors.
def profile(rows):
    dets=[abs(a*d-b*c) for (a,b),(c,d) in combinations(rows,2)]
    nz=[x for x in dets if x]
    if nz:
        z=0
        for x in nz:z=gcd(z,x)
        return (2,z)
    if any(a or b for a,b in rows):
        z=0
        for a,b in rows:z=gcd(z,gcd(abs(a),abs(b)))
        return (1,z)
    return (0,1)
chains=proper=checks=returnChanges=0
for _ in range(100):
    rows=[];old=(0,1);strict=0;last=old[1]%5
    for t in range(60):
        v=(rng.randint(-64,64),rng.randint(-64,64));rows.append(v)
        new=profile(rows);checks+=1
        assert new[0]>=old[0]
        if new!=old:
            strict+=1;proper+=1
            if new[0]==old[0]:assert old[1]%new[1]==0 and old[1]>=2*new[1]
        out=new[1]%5
        returnChanges+=out!=last;last=out;old=new
    assert strict <= 2+7+15 # m=2, L=7 determinant phase bound
    chains+=1
print(f'{chains} exact integer 2D module chains, {checks} minor/gcd steps, {proper} strict profile changes, {returnChanges} nonmonotone invariant-output changes')
print('Toy finite controls; no claim historical native code/trace serialization or full proof normalization.')
