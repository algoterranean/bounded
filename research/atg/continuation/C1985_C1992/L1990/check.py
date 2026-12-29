from itertools import product
from random import Random
rng=Random(1990)
maps=early=deep=trials=0
for n in range(1,4):
    for ell in range(n+1,6):
        k=ell//n
        for _ in range(5):
            G={x:rng.randrange(1<<ell) for x in range(1<<n)}
            maps+=1
            def split(y):
                return [(y>>(ell-n*(i+1)))&((1<<n)-1) for i in range(k)]
            def dec(x,r):
                if r==0:return (x,),1
                out=[]; cost=1
                for a in split(G[x]):
                    b,c=dec(a,r-1);out.extend(b);cost+=c
                return tuple(out),cost
            for y in set(G.values()):
                i=next(i for i in range(1<<n) if G[i]==y)
                assert G[i]==y and all(G[j]!=y for j in range(i))
                early+=1
            rows=[(dec(x,r)[0],r,x,dec(x,r)[1]) for r in range(1,4) for x in G]
            for target,r,i,c in rows:
                # Candidate verification is exact equality to a tagged toy
                # positive/negative target. Small finite control only.
                def trial(s):
                    for d in range(1,min(s,3)+1):
                        for x in range(min(s,(1<<n)-1)+1):
                            out,cost=dec(x,d)
                            if cost<=s and out==target:return d,x
                    return None
                bound=max(r,i,c)
                hit=None
                for s in range(1,bound+1):
                    hit=trial(s)
                    if hit:break
                assert hit is not None and dec(hit[1],hit[0])[0]==target
                trials+=1
                if r>1:deep+=1
print(f'{maps} actual finite maps; {early} exact first inverse checks; {deep} fixed-depth decoded targets; {trials} successful verified bounded dovetails')
