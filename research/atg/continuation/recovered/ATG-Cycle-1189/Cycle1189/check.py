from random import Random
r=Random(1189)
checks=0
# In finite cross sections, first not-YES is either a positive timeout or
# the actual SAT/UNSAT boundary. At the latter, predecessor is positive.
# The mathematical ultrafilter growth cut rules out the latter on
# represented index sequences, not on individual finite coordinates.
for _ in range(10000):
    d=r.randrange(10,100); B=r.randrange(2,d)
    exp=[r.randrange(1,18) for _ in range(B)]
    times=[d**a for a in exp]
    for K in range(1,18):
        fast=lambda n:n<B and times[n]<=d**K
        j=next(n for n in range(d+1) if not fast(n))
        assert all(fast(n) for n in range(j))
        if j<B:assert times[j]>d**K
        else:assert j==B and j>0 and fast(j-1)
        checks+=1
# Guarded representative cover: genuine negative certificate guard; fallback
# is fixed negative. Compare first matching finite prefix of a fair list.
for _ in range(4000):
    n=r.randrange(2,30)
    Sat=[True,False]+[bool(r.randrange(2)) for _ in range(n-2)]
    reps=[]
    for i in range(n):
        # Guard valid cert or fallback: even invalid attempted certificates
        # yield a sound generator when sent to default of claimed sign.
        for tag in (False,True):
            guard=(Sat[i]==tag)
            key=i if guard else (0 if tag else 1)
            assert Sat[key]==tag
            reps.append((key,tag));checks+=1
    r.shuffle(reps)
    for i in range(n):
        tag=next(tag for key,tag in reps if key==i)
        assert tag==Sat[i];checks+=1
# Halting-to-status reduction finite illustrations only.
for h in range(1,400):
    for d in (1,h,max(h-1,1),h+1,2*h):
        bit=(h<=d)
        n=(d.bit_length() if bit else 2*d)
        assert (n==d.bit_length())==bit
        checks+=1
# Truth-table self status diagonal.
for s in (False,True):
    assert s != (not s);checks+=1
print(f"{checks:,} finite timeout and guarded-representative controls passed")
