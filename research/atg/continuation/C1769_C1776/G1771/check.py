from random import Random
rng=Random(1771)
# Symbolic stage exponents, no giant unary allocation.
checks=0
for i in range(1,8):
    for d in range(1,40):
        j=i+1
        for m in [max(2,j,d+1),max(20,j,d+2),100]:
            assert m**(j+1)>d*m**(i+1)
            checks+=1
# Finite strict descents below own extra carrier cannot encounter that key.
runs=steps=other=0
for _ in range(12000):
    count=rng.randrange(2,12)
    T=[(i+1)*rng.randrange(100,200) for i in range(count)]
    i=rng.randrange(count);current=rng.randrange(T[i])
    while current>0:
        assert current<T[i]
        extras=[j for j in range(count) if T[j]==current]
        assert i not in extras
        if extras:
            assert all(j!=i for j in extras);other+=1;break
        if rng.randrange(6)==0:break
        current=rng.randrange(current);steps+=1
    runs+=1
# Toy common pure function tables (not crypto) ensure same shared-term values
# despite different branch-specific generator data/calls.
common=0
for _ in range(1000):
    table={}
    def pure(a):
        if a not in table:table[a]=rng.randrange(1<<40)
        return table[a]
    p=rng.randrange(1<<20);f=rng.randrange(1<<20)
    v0=[p,f]
    for i in range(20):v0.append(pure((i,v0[-1],v0[-2])))
    for i in range(20):pure(('branch-',i,rng.randrange(1<<40)))
    v1=[p,f]
    for i in range(20):v1.append(pure((i,v1[-1],v1[-2])))
    for i in range(20):pure(('branch+',i,rng.randrange(1<<40)))
    assert v0==v1;common+=len(v0)
print(f'PASS {checks} symbolic cofinal scales; {runs} below-extra descent runs; {steps} strict decreases; {other} other-target exits; {common} common pure term values')
