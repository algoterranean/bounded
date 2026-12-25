"""Finite component controls, not a formal proof of independence."""

# results/Z/cycle227.md block 0
for mask in range(1,256):
    A=[i for i in range(8) if mask>>i&1]
    v=max(A)
    for j in (2,1,0):
        if v>>j&1:
            B=[w for w in A if w>>j==(v>>j)-1]
            if B: v=max(B)
    assert v==min(A)
print('Z227 255')


# results/X/cycle230.md block 0
from itertools import product
count=0
# 3-level binary tree, leaf price always finite
for flags in product((False, True), repeat=14):
    small=[False]+list(flags)
    i=0
    while 2*i+2<len(small):
        a,b=2*i+1,2*i+2
        if small[a] and small[b]:
            break
        i=a if not small[a] else b
    assert not small[i]
    assert 2*i+2>=len(small) or (small[2*i+1] and small[2*i+2])
    count+=1
print("X230",count)


# results/L/cycle231.md block 0
from itertools import combinations
from random import Random
rng=Random(231)
trials=0
for t in range(2,5):
  for k in range(2,5):
    N=1+(k-1)*t*(t-1)//2
    for _ in range(100):
      facets=[frozenset({i}) for i in range(N)]
      facets += [frozenset(rng.sample(range(N), rng.randrange(1,t)))
                 for __ in range(3*N)]
      live=lambda S:any(S<=F for F in facets)
      I=set(range(N))
      got=False
      for r in range(t-1,0,-1):
        assert not any(live(frozenset(S)) for S in combinations(I,r+1))
        selected=[]
        while len(selected)<k:
          S=next((frozenset(S) for S in combinations(I,r)
                  if live(frozenset(S))),None)
          if S is None: break
          selected.append(S)
          I-=S
        if len(selected)==k:
          assert all(not live(S|T) for S,T in combinations(selected,2))
          got=True
          break
        assert all(len(S)==r for S in selected)
      assert got
      trials+=1
print("L231",trials)


# results/G/cycle232.md block 0
from itertools import product
from random import Random
rng = Random(232)
M, N = 3, 4
functions = list(product(range(M), repeat=N))
for k in range(1000):
    constraints = [(rng.randrange(N), {x for x in range(M) if rng.randrange(2)})
                   for _ in range(rng.randrange(10))]
    allowed = [set(range(M)) for _ in range(N)]
    counts = [0]*N
    for i, subset in constraints:
        new = allowed[i] & subset
        counts[i] += int(new != allowed[i])
        allowed[i] = new
    actual = {f for f in functions if all(f[i] in a for i,a in constraints)}
    assert actual == set(product(*allowed))
    assert max(counts) <= M
print("G232: 1000 factored constraint systems")


# results/D/cycle235.md block 0
from itertools import product
checks=0
for h in (1,2):
    tails=[tuple(w) for n in range(1,h+1) for w in product((0,1),repeat=n)]
    fs=list(product(tails,repeat=4)); ss=[w for w in tails if len(w)<h]
    assert len(fs)+len(ss)==(2**(h+1)-2)**4+(2**h-2)
    code={('f',f):i for i,f in enumerate(fs)}
    code.update({('t',t):len(fs)+i for i,t in enumerate(ss)})
    s=(len(code)+8)//9+1
    packed={x:(i//9,(i//3)%3,i%3) for x,i in code.items()}
    assert len(set(packed.values()))==len(code)
    assert all(c[0]<s-1 for c in packed.values())
    for f in fs:
        for a in range(4):
            for u in (0,1):
                expected=(u,)+f[a]; output=[u]; rem=f[a]; steps=1
                while rem:
                    output.append(rem[0]);steps+=1;rem=rem[1:]
                    if rem: assert ('t',rem) in code
                assert tuple(output)==expected and steps==len(expected)
                checks+=1
print('D235 policy control',checks) # 10496

