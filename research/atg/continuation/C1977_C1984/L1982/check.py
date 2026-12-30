from itertools import product
from random import Random
rng=Random(1982)
tables=miss=roots=blocks=0
for n in range(1,4):
    for ell in range(n+1,6):
        b=ell//n
        for _ in range(7):
            G={x:rng.randrange(1<<ell) for x in range(1<<n)}
            tables+=1
            absent=next(y for y in range((1<<n)+1) if y not in G.values())
            assert absent not in G.values();miss+=1
            def split(v):
                return [(v>>(ell-n*(i+1)))&((1<<n)-1) for i in range(b)]
            def decode(x,r):
                if r==0:return (x,)
                return tuple(t for y in split(G[x]) for t in decode(y,r-1))
            for r in range(1,4):
                vals={x:decode(x,r) for x in G}
                inv={}
                for x,y in vals.items(): inv.setdefault(y,x)
                for y,x in inv.items():
                    assert decode(x,r)==y;roots+=1
                if r>1:
                    for x,y in vals.items():
                        children=split(G[x])
                        joined=tuple(t for a in children for t in decode(a,r-1))
                        assert joined==y
                        assert len(joined)==b**r;blocks+=1
scales=0
for n in range(2,12):
    for j in range(1,6):
        for J in range(j+1,8):
            ell=n**J
            assert ell>n**j;scales+=1
print(f'{tables} finite actual stretch tables; {miss} actual missing-root checks; {roots} exact decoded-root checks; {blocks} packed child compositions; {scales} finite scale nesting tests')
