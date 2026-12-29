from produce import *
from random import Random
rng=Random(2107);st={'cases':0,'sat':0,'unsat':0,'rows':0,'without_preprocess':0,'direct_rows':0}
for _ in range(250):
    n=rng.randrange(0,7)
    C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for j in range(rng.randrange(0,5))) if n else () for i in range(rng.randrange(0,12))]
    truth=any(yes(C,dict(enumerate(w,1))) for w in product((0,1),repeat=n))
    z,w,P,out,S=solve(C,n,cap=6)
    assert z==('yes' if truth else 'no')
    st['cases']+=1;st['sat' if truth else 'unsat']+=1;st['rows']+=len(P.lines)
    z,w,P,out,S=solve(C,n,cap=6,reduce=False)
    assert z==('yes' if truth else 'no')
    st['without_preprocess']+=1;st['direct_rows']+=len(P.lines)
print('random exact raw proof/witness controls',st)
# Dense clause interaction in coordinates but low separator path; clauses
# enforce x_i = x_{i+1}, with endpoint contradiction. No raw preprocessing
# here to demonstrate actual bounded-interface resolution certificate itself.
for n in (8,32,128):
    C=[(1,)]+[c for i in range(1,n) for c in ((-i,i+1),(i,-i-1))]+[(-n,)]
    z,w,P,out,S=solve(C,n,cap=3,reduce=False)
    assert z=='no' and S['width']<=2 and not P.lines[out[0]]
    print('bounded separator contradiction',n,'raw width',S,'source proof rows',len(P.lines))
# At least one actual SCC contradiction and one genuine non-growing DP
# contradiction, including duplicate/taut raw clauses.
fixtures=[
 [(1,2),(-1,2),(1,-2),(-1,-2)],
 [(1,2,3),(-1,2,3),(1,-2,-3),(-1,-2,-3),(2,-3),(-2,3)],
 [(1,-1),(2,),(2,2),(-2,)]
]
for C in fixtures:
    n=max(abs(l) for c in C for l in c);z,w,P,out,S=solve(C,n,cap=4)
    assert z=='no';print('raw preprocessing UNSAT receipt',len(P.lines),S)
# cap miss never misreported as negative; positive partial DAG goals still checked.
C=[tuple(range(1,9)),tuple(-i for i in range(1,9))]
z,w,P,out,S=solve(C,8,cap=2,reduce=False);assert z=='unknown'
print('cap miss unknown, all residual receipt goals checked')
