"""Finite adaptive-length independent tape count and forest mass controls."""
import random,itertools
rng=random.Random(1819)
checks=total=0
for W in range(3,8):
    for hs in range(1,5):
        for g in range(0,3):
            H,G=1<<hs,1<<g
            # Two independent W-bit tapes. Width of second selected by first.
            lens=[(W-1,W-1),(W-1,W)]
            guesses={(w,c,l):(rng.randrange(1<<l[0]),rng.randrange(1<<l[1]))
                     for w in range(H) for c in range(G) for l in lens}
            found=0
            for x,y in itertools.product(range(1<<W),repeat=2):
                l=lens[(x>>(W-2))&1]
                actual=(x>>(W-l[0]), y>>(W-l[1]))
                # adversarial choice of state and control after seeing both tapes
                found+=any(guesses[w,c,l]==actual for w in range(H) for c in range(G))
            # Count exact tape assignments in fixed-width union.
            bound=H*G*sum(1<<(2*W-sum(l)) for l in lens)
            assert found<=bound;total+=1<<(2*W);checks+=1
print(checks,'adaptive-width joint-count instances;',total,'independent tape pairs')
forest=0
for _ in range(3000):
    roots=[rng.randrange(2,100000) for __ in range(rng.randrange(1,6))]
    todo=roots[:];allnodes=[]
    while todo:
        a=todo.pop();allnodes.append(a)
        rem=a//2
        for _j in range(rng.randrange(0,4)):
            if rem<2:break
            c=rng.randrange(2,rem+1);rem-=c;todo.append(c)
    assert sum(allnodes)<=2*sum(roots)
    forest+=len(allnodes)
print('3000 forests;',forest,'charged nodes, mass ≤ 2 root mass')
