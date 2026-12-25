"""Finite synthetic Hall, suffix, and prescribed-length controls.
No actual PV-stage solve, EF check or general symbolic arithmetic proof."""
from itertools import product
from random import Random
rng=Random(581)

def hall(L,m):
    n=len(L); match=[-1]*m
    def aug(i,seen):
        for j in L[i]:
            if j in seen:continue
            seen.add(j)
            if match[j]<0 or aug(match[j],seen):
                match[j]=i;return True
        return False
    for i in range(n):aug(i,set())
    left_match={i:j for j,i in enumerate(match) if i>=0}
    if len(left_match)==n:return None
    I=set(range(n))-left_match.keys(); J=set();todo=list(I)
    while todo:
        i=todo.pop()
        for j in L[i]:
            if j==left_match.get(i):continue
            if j in J:continue
            J.add(j);k=match[j];assert k>=0
            if k not in I:I.add(k);todo.append(k)
    assert J==set().union(*(L[i] for i in I))
    assert len(J)<len(I)
    return I,J
cases=bad=0
for _ in range(400):
    n,m=rng.randrange(1,7),rng.randrange(0,7)
    L=[{j for j in range(m) if rng.random()<.45} for i in range(n)]
    h=hall(L,m)
    brute=any(len(set(x))==n for x in product(*L))
    assert (h is None)==brute
    if h is not None:
        I,J=h
        # Any actual selection of slots from these lists must repeat a value.
        assert all(len(set(x))<len(I) for x in product(*(L[i] for i in I)))
        bad+=1
    cases+=1

suffix=0
for p in range(9):
    for d in range(7):
        for _ in range(12):
            fixed={j:rng.randrange(2) for j in range(d) if rng.random()<.5}
            slots=[(p<<d)|s for s in range(1<<d) if all((s>>j)&1==b for j,b in fixed.items())]
            assert len(slots)==1<<(d-len(fixed))
            brute=[x for x in range(p<<d,(p+1)<<d) if x>>d==p and all((x>>j)&1==b for j,b in fixed.items())]
            assert slots==brute
            suffix+=1
lengths=0
for ell in range(12):
    slots=[x for x in range(1<<max(ell,1)) if x.bit_length()==ell]
    if ell==0:assert slots==[0]
    else:
        assert len(slots)==1<<(ell-1)
        assert all(x>>(ell-1)==1 for x in slots)
        if ell>1:assert [sum(x%2==b for x in slots) for b in (0,1)]==[1<<(ell-2)]*2
        else:assert slots==[1]
    lengths+=1
print(f"explicit_list_cases={cases} hall_failures={bad} suffix_cases={suffix} fixed_lengths={lengths}")
