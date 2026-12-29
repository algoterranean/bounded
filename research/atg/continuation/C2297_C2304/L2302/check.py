from portfolio import *
from itertools import product
import random

# Toy genuinely code-searching learner, fixed explicit pool of unit-forced keys.
# For real W no enumeration efficient in universe size is assumed.
def key(w):return enc([[(i,v)] for i,v in enumerate(w)])
pool=(key((0,)),key((1,)))
def first(E,ep,u,A,zprev=None):
    # Uses actual code rows. W has no supplied prior dictionary list in its logic.
    q,rs=ep
    for j,F in enumerate(pool):
        M=N.Machine(tuple(Q.unmark(F)),5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        M.run(2*len(A)*(len(Q.unmark(F))+2)+1)
        assert M.s>=q
        if M.s==q+1:return F,Q.mark((j,))
    return pool[0],Q.mark((0,))
def second(E,ep,u,A,F,z):
    old=Q.decode(E,F,u,z,ep)
    j=int(old.yes)
    return pool[j],Q.mark((j,))

def rank_mod(A,p):
    M=[list(r) for r in A];r=0
    for c in range(len(M[0]) if M else 0):
        j=next((j for j in range(r,len(M)) if M[j][c]%p),None)
        if j is None:continue
        M[r],M[j]=M[j],M[r]
        a=pow(M[r][c]%p,-1,p);M[r]=[(x*a)%p for x in M[r]]
        for j in range(len(M)):
            if j!=r:
                a=M[j][c]
                M[j]=[(x-a*y)%p for x,y in zip(M[j],M[r])]
        r+=1
        if r==len(M):break
    return r
cols=((),(0,),(1,))
# Full finite W source over all encoded ports; query paths are actual dummy-Q-replayed
# even if an original challenge fails. No independent matrix of invented answer labels.
cache={};queries={};qcount=qbits=passcount=0
def get(A):
    if A not in cache:cache[A]=compile_portfolio(A)
    return cache[A]
def trace(A):
    global qcount,qbits,passcount
    E,ep,u=get(A)
    F,w=first(E,ep,u,A);z,a,t=run_portfolio(E,ep,u,A,F)
    G,v=second(E,ep,u,A,F,z);p,b,t2=run_portfolio(E,ep,u,A,G)
    ok0=Q.qcheck(E,u,F,w,z,ep);ok1=Q.qcheck(E,u,G,v,p,ep)
    qcount+=2;qbits+=len(z)+len(p);passcount+=ok0+ok1
    return (F,G),ok0 and ok1
for c in (1,2):
    S=set();wins=[]
    for A in product(cols,repeat=c):
        row,win=trace(A);S.update(row)
        if win:wins.append(A)
    M=[[int(Q.val(F,Q.mark(w))) for w in cols] for F in sorted(S)]
    r=rank_mod(M,2)
    assert S==set(pool) and r==2
    if c==1:assert not wins and r>c
    else:assert ((0,),(1,)) in wins and ((1,),(0,)) in wins and r==c
    print('literal W source capacity',c,'ports',len(cols)**c,'queries',len(S),'rank F2',r,'fully covered actual ports',len(wins),flush=True)
print('actual full packet controls',qcount,qbits,'passing original challenges',passcount,flush=True)
# Literal compiler tests on arbitrary malformed/satisfiable raw words and exact
# width mismatch. Actual physical terminals, independent host Val only checks result.
rng=random.Random(2302)
A=((1,0),(0,1),())
E,ep,u=get(A);cases=0
for n in range(0,4):
    for i in range(18):
        cnf=[[(rng.randrange(max(n,1)),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(0,4))]
        F=enc(cnf)
        run_portfolio(E,ep,u,A,F,False);cases+=1
        raw=tuple(Q.unmark(F))
        if raw:
            run_portfolio(E,ep,u,A,Q.mark(raw[:-1]),False);cases+=1
print('additional literal physical terminal vs historical raw Val checks',cases,flush=True)

# Weighted modular rank: minimum basis cost equals cumulative rank increments
# under actual witness word length. No claim minimum arbitrary hitting-cover cost.
def grade_cost(M,cols,p):
    widths=sorted(set(map(len,cols)));prev=cost=0
    for b in widths:
        ids=[i for i,w in enumerate(cols) if len(w)<=b]
        r=rank_mod([[row[i] for i in ids] for row in M],p)
        assert r>=prev
        cost+=(2*b+2)*(r-prev);prev=r
    return cost,prev
from itertools import combinations
checks=0
cols2=tuple(w for b in range(3) for w in product((0,1),repeat=b))
for p in (2,3,5):
    for t in range(50):
        Fs=[enc([[(j,rng.randrange(2)) for j in range(rng.randrange(1,3))]
                 for _ in range(rng.randrange(0,3))]) for i in range(5)]
        M=[[int(Q.val(F,Q.mark(w))) for w in cols2] for F in Fs]
        cost,r=grade_cost(M,cols2,p)
        candidates=[]
        for Is in combinations(range(len(cols2)),r):
            sub=[[row[i] for i in Is] for row in M]
            if rank_mod(sub,p)==r:candidates.append(sum(2*len(cols2[i])+2 for i in Is))
        assert cost==min(candidates)
        checks+=1
V=[[int(Q.val(F,Q.mark(w))) for w in cols] for F in pool]
assert grade_cost(V,cols,2)==(8,2)
print('actual witness graded modular minimum basis comparisons',checks,'toy active source minimum cost 8',flush=True)
# Uniform actual FP code-reading escape for the bare portfolio family:
# q parsed from unary code header is larger than each stored witness width.
# A single unit on variable q needs exactly q+1 marked witness bits.
A=((0,),)
E,ep,u=compile_portfolio(A)
q=E.index(0)
assert q==ep[0] and q>max(map(len,A))
F=enc([[(q,1)]])
w=Q.mark((1,)*(q+1))
assert Q.val(F,w)
z,hit,t=run_portfolio(E,ep,u,A,F)
assert hit is None and Q.qcheck(E,u,F,bytearray(),z,ep) and not Q.qcheck(E,u,F,w,z,ep)
print('actual uniform q-unit escape from bare portfolio',q,'raw marked bits',len(F),'packet bits',len(z),'physical steps',t,flush=True)
