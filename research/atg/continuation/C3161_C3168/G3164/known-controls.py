from knownA3164 import *
from random import Random
rng=Random(3164)
def tensor(Ms):
    n=len(Ms);return tuple(Ms[h][i][j]for i,j,h in product(range(n),repeat=3))
cases=[
    ('yes',[identity(2),[[1,0],[0,0]]]),
    ('no-idem',[identity(2),[[0,1],[1,1]]]),
    # Both B,C idempotent, noncommuting, identity slice.
    ('no-comm',[identity(3),[[1,0,0],[0,0,0],[0,0,0]],[[1,1,0],[0,0,0],[0,0,0]]])
]
checks=0
for tag,Ms in cases:
    n=len(Ms);T=tensor(Ms)
    # nontrivial original first-mode change; still known invertible slice0.
    A=identity(n);A[0][1]=1
    T=S.env['rectangular'](T,(n,n,n),(A,identity(n),identity(n)))
    r,p=compile_known_A(T,n,[0]);assert r==tag
    if r=='yes':assert cp(T,n,p[:-1],lambda a,b:a&b)
    else:
        G,f,m,_=S.parse_packet(p,(n,n,n),n);nn,mon=R.dims_eq((n,n,n),n)
        for _ in range(5):
            x=[rng.getrandbits(m)for _ in range(nn)]
            assert P.evalg(G,x+[0]*(nn+len(T)),f)==0
            assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
            checks+=1
        if r=='no-comm':
            # Actual certificate ignores Boolean placeholder lane semantically.
            todo=[len(G)-1];seen=set();used=set()
            while todo:
                g=todo.pop()
                if g in seen:continue
                seen.add(g);op,a,b=G[g]
                if op==2:used.add(a)
                if op in (3,4):todo.extend((a,b))
            assert all(i<nn+len(T)for i in used)
            # Compare with all zero Boolean lane at formal residual points.
            for _ in range(5):
                x=[rng.getrandbits(m)for _ in range(nn)]
                e=R.eval_p(T,mon,x,f)
                assert P.evalg(G,x+e[:len(T)]+[0]*nn,f)==1;checks+=1
    print('actual known-A compiler',tag,'side',n,'output bits',len(p),flush=True)
print('known-A field identity pairs',checks)
