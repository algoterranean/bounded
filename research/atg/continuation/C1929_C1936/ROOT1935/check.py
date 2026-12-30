"""Finite semantic self-diagonal and exact power budget (not full EvalAccept)."""
from itertools import product

forms=[(((1,),(-1,)),1),(((1,),),1),(((),),1)]
def sat(f,n):
    return any(all(any(a[abs(x)-1] == (x>0) for x in cl) for cl in f)
               for a in product((False,True),repeat=n))
truth=[sat(f,n) for f,n in forms]
code="E_R: check literal self-parameter and miss tag"
u="1"*4
p=(code,u)
# each z can be short/long; long accepts uncapped, not within cap
zs=("s","long")
rows=list(product(range(len(forms)),range(len(zs)),("miss","unsafe")))
assert len(rows)==12
sound=short_miss=long_miss=nonempty_sound=0
for bits in product((0,1),repeat=len(rows)):
    R={row for row,b in zip(rows,bits) if b}
    # E takes its actual self-code parameter and checks the same R table.
    def execute(actual_p,f,z):
        assert actual_p==p
        return (f,z,"miss") in R
    accepts={(f,z) for f in range(len(forms)) for z in range(len(zs)) if execute(p,f,z)}
    capped={f for f,z in accepts if z==0}
    is_sound=all((not truth[f] and f not in capped) if tag=="miss"
                 else (truth[f] and f in capped) for f,z,tag in R)
    if not is_sound: continue
    sound+=1;nonempty_sound+=bool(R)
    assert all(not truth[f] for f,z in accepts)
    assert not any(tag=="unsafe" for f,z,tag in R)
    assert not (R & {(f,0,"miss") for f in range(len(forms))})
    long_miss+=len(R)
    short_miss+=sum(1 for f,z,tag in R if z==0 and tag=="miss")
assert short_miss==0 and nonempty_sound>0
checks=0
for K,C,a in product(range(1,7),(1,2,7,19),(2,3,5,17)):
    for d in range(2,401):
        m=d//(2*K)
        if m<1 or d+C>a**m or C*3**K>a**(d-K*m): continue
        for b in (0,1,a**m//2,a**m):
            assert C*(d+a+b+C)**K<=a**d
            checks+=1
print({"relations":2**len(rows),"sound_relations":sound,"sound_nonempty":nonempty_sound,
       "sound_long_miss":long_miss,"sound_short_miss":short_miss,"exact_power_checks":checks})
