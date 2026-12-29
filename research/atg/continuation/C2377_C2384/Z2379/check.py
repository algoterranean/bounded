from single import *
from itertools import product
import random
rng=random.Random(2379)
# Genuine historical source literal Val portfolio, legal and malformed raws.
A=((1,),(0,));E,ep,u=compile_portfolio(A)
real=0;srcbits=0;micro=0;targetbits=0;rejects=0
for F in [enc([[(0,1)]]),enc([[(0,0)]]),enc([[(0,0)],[(0,1)]]),Q.mark((0,1))]:
    raw=tuple(Q.unmark(F));rows=srcrows(ep,raw);T=len(rows)-1
    w=next((a for a in A if Q.val(F,Q.mark(a))),None)
    assert (rows[-1][1]==ep[0])==(w is not None)
    rec=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),w))
    assert Q.qcheck(E,u,F,bytearray(),rec,ep)
    actual=physical(Compiled(ep),raw,S(T));mapped=translate(ep,raw,rows)
    assert actual==mapped
    assert reverse(ep,actual,T)==rows
    dense=pack_dense(Compiled(ep),raw,actual,T+2)
    assert check_dense(Compiled(ep),raw,S(T),T+2,dense,w is not None)
    # initial cell under altered data is an invalid supplied history.
    corrupt=bytearray(dense);header=header_size(ep[0],len(raw),T+2)
    corrupt[header]^=1
    assert not check_dense(Compiled(ep),raw,S(T),T+2,corrupt,w is not None)
    assert not check_dense(Compiled(ep),raw,S(T),T+2,dense,w is None)
    targetbits+=8*len(dense);rejects+=2
    assert mapclock(len(raw)+2,T,clock(len(raw)+2,T,len(Q.unmark(u))))==clock(len(raw)+2,S(T),2*len(Q.unmark(u))+4)
    real+=1;srcbits+=len(rec);micro+=len(actual)-1
    print('actual source',T,'single-tape target',len(actual)-1,'verdict',actual[-1][1],flush=True)
# Truly moving five heads and varying writes via native concrete table,
# predetermined terminal after fixed q, not a SAT algorithm. All moves/writes.
moves=set();tests=0
for q in range(1,8):
    for rep in range(8):
        arr=[]
        for s in range(q):
            for a in range(4):
                for ww in product(range(3),repeat=5):
                    acts=tuple(rng.randrange(3) for _ in range(11));moves.update(acts)
                    arr.append(N.Row(s+1 if s+1<q else q+rep%2,acts))
        rs=tuple(arr);E0=N.serialize(rs,q,5);ep0=N.parse(E0,5)
        raw=tuple(rng.randrange(2) for _ in range(5))
        rows=srcrows(ep0,raw);T=len(rows)-1
        got=physical(Compiled(ep0),raw,S(T));assert got==translate(ep0,raw,rows)
        assert reverse(ep0,got,T)==rows
        tests+=1;micro+=len(got)-1
assert moves=={0,1,2}
nclocks=0
for b in range(2,16):
    for T in range(1,80):
        d=1
        while b**d<T:d+=1
        for extra in (0,2,7):
            C=clock(b,T,d+extra);D=mapclock(b,T,C)
            assert D==clock(b,S(T),2*(d+extra)+4)
            assert [min(T,x) for x in D]==clock(b,T,len(D)-1)
            nclocks+=1
print('genuine source Q',real,'bits',srcbits,'moving-head explicit table controls',tests,'matched physical target transitions',micro,'clock checks',nclocks,'dense target bits',targetbits,'invalid record rejections',rejects)
