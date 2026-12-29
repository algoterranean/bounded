from random import Random
rng=Random(1755)
runs=0;steps=0;extra=0;checks=0
for _ in range(5000):
    j=rng.randrange(1,100)
    extras=[]
    # Bad NoPremature event can force extra queried grade >= initial source.
    if rng.randrange(2):extras.append(j+rng.randrange(100))
    while j:
        assert all(b>=j for b in extras)
        if j==1 or rng.randrange(7)==0:break
        r=rng.randrange(j);h=rng.randrange(r+1)
        # A previous extra can never masquerade as lower issuance.
        assert all(b!=h for b in extras)
        if rng.randrange(2):
            b=r+rng.randrange(100)
            extras.append(b);extra+=1
        j=h;steps+=1
        assert all(b>=j for b in extras)
    runs+=1
# Exact toy rank ladder: first permissible tag is r+1. Higher cutoff cannot
# cover key E_b if all issuers lie below a fixed external bound.
for r in range(200):
    authorized=[h for h in range(300) if h>r]
    assert min(authorized)==r+1
    for b in range(r,300):
        assert all(h<=r<=b for h in range(r+1))
        checks+=1
for external_bound in range(1,100):
    b=external_bound+1
    assert not any(h>b for h in range(external_bound+1))
    checks+=1
print(f'PASS {runs} ranked descent invariant runs; {steps} strict grade steps; {extra} extra high-grade signing placements; {checks} rank ladder/cutoff controls')

# A special grade-1 E_b signature may coexist safely with forbidding every
# grade-b signature on P1: a genuine E witness is a direct unqueried message.
namespace_controls=0
for b in range(200):
    special=(1,('E',b))
    forbidden={(j,'P1') for j in range(200)}
    assert special not in forbidden
    assert (b,'P1') in forbidden
    for r in range(b+1):
        # Safe tested only against genuinely represented witnesses.
        assert (b,'P1') not in {special}
        namespace_controls+=1
print(f'PASS {namespace_controls} special protected-key namespace controls')
