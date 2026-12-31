"""Exact deepest-repair blackbox and bounded-lag controls.
Native literal Val fixtures are EASY; access restriction is the test interface,
not an assertion these formulas are cryptographically hard."""
from pathlib import Path
from itertools import product
from collections import deque
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,val

def path(bits):
    n=0;out=[]
    for b in bits:out.append(n);n=2*n+1+b
    return out

def generated(d):
    paths=[(bits,path(bits))for bits in product((0,1),repeat=d)]
    return [(bits,p,sum(1<<i for i,b in zip(p,bits)if b),
             next((i for i,b in reversed(list(zip(p,bits)))if not b),None))
            for bits,p in paths]

def optimum(d):
    vals=[]
    for i in range(2**d-1):
        a=tuple((i>>j)&1 for j in range(d))
        F=mark(N.encode_formula([[(j,bool(b))]for j,b in enumerate(a)]))
        w=mark(a)
        assert val(F,w)
        vals.append((F,w))
    forms=generated(d); terminal=forms[-1][2]
    Q=deque([(0,0)]);seen={0};checked=0
    while Q:
        mask,s=Q.popleft()
        if mask&terminal==terminal:return s,len(seen),checked,len(vals)
        for bits,p,need,missing in forms:
            if need&mask!=need or missing is None:continue
            checked+=1
            F,w=vals[missing];assert val(F,w)
            new=mask | (1<<missing)
            if new not in seen:seen.add(new);Q.append((new,s+1))
    raise AssertionError
S=P=V=0
for d in range(1,5):
    count,states,tests,native=optimum(d);assert count==2**d-1
    print("depth",d,"optimal fresh witnesses",count,"reachable acquisition states",states,"actual valid reply probes",tests)
    S+=states;P+=tests;V+=native
rng=Random(3265);updates=goodsteps=cases=0
for d,lag in product(range(1,9),range(0,6)):
    for _ in range(16):
        truth=[rng.randrange(2) for i in range(2**d-1)]
        a=[0]*d;old=-1;rised=0;u=0
        while True:
            p=path(a)
            assert all(not b or truth[i]for i,b in zip(p,a))
            wrong=[j for j,(i,b) in enumerate(zip(p,a))if not b and truth[i]]
            if not wrong:break
            j=wrong[0]
            # non-near repairs interleaved; count only bounded-lag events.
            i=rng.choice(wrong if rng.randrange(2) else [h for h in wrong if h<=j+lag])
            rised+=i<=j+lag
            old=sum(b<<(d-1-j)for j,b in enumerate(a))
            a[i]=1;a[i+1:]=[0]*(d-i-1)
            assert sum(b<<(d-1-j)for j,b in enumerate(a))>old
            u+=1
        assert rised<=d*2**lag
        updates+=u;goodsteps+=rised;cases+=1
print("native all-positive tree rows",V,"BFS states",S,"actual witness probes",P)
print("mixed near/far correction controls",cases,"all updates",updates,"bounded-lag updates",goodsteps)
