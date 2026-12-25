from random import Random
from itertools import product
rng=Random(294)
def raw(cs):
    return ''.join('000'+''.join(('010' if v else '011')+'100'*i+'101' for i,v in c)+'001' for c in cs)
def sat(cs,w):return all(any(bool(w[i-1])==v for i,v in c) for c in cs)
def pad(length):
    assert length%3==0 and length>=231
    b=next(b for b in range(8) if (length//3-11*b)%8==0)
    a=(length//3-11*b)//8
    assert a>=0
    clauses=[[(1,True),(1,False)]]*a+[[(1,True),(1,False),(1,True)]]*b
    assert len(raw(clauses))==length
    return clauses
def exact_pair(G,T):
    M=max(len(raw(G)),len(raw(T)))+231
    return G+pad(M-len(raw(G))),T+pad(M-len(raw(T)))
checks=0
for d in range(2,5):
    for _ in range(300):
        X=[[(rng.randrange(1,d+1),bool(rng.randrange(2))) for j in range(rng.randrange(1,4))] for k in range(rng.randrange(1,6))]
        L=[[(i+d if s else i,False) for i,s in C] for C in X]
        R=[C for i in range(1,d+1) for C in [[(i,True),(i+d,True)],[(i,False),(i+d,False)]]]
        T=[[(2*d,True),(2*d,False)]]
        L,TL=exact_pair(L+T,T)
        R,TR=exact_pair(R+T,T)
        assert len(raw(L+TR))==len(raw(TL+R))==len(raw(L+R))==len(raw(TL+TR))
        assert sat(L+TR,[0]*(2*d))
        assert sat(TL+R,[0]*d+[1]*d)
        for x in product((0,1),repeat=d):
            y=tuple(1-z for z in x)
            assert sat(X,x)==sat(L+R,x+y)
            checks+=1
        ls={w for w in product((0,1),repeat=2*d) if sat(L,w)}
        rs={w for w in product((0,1),repeat=2*d) if sat(R,w)}
        assert bool(ls&rs)==any(sat(X,x) for x in product((0,1),repeat=d))
print('A294: 900 padded actual raw local-pair profiles;',checks,'seed assignment checks; 900 exact cover intersections')
