from itertools import product
from random import Random
R=Random(1159)
# Small brute-force test of selector padding e.g. Disj(F, fixed unsat PHP).
def eval_cnf(cnf,env):
    return all(any(env[abs(i)]==(i>0) for i in c) for c in cnf)
def php(p,h):
    def v(i,j):return i*h+j+1
    cnf=[tuple(v(i,j) for j in range(h)) for i in range(p)]
    cnf += [(-v(i,j),-v(k,j)) for i in range(p) for k in range(i+1,p) for j in range(h)]
    return cnf
checks=0
for _ in range(120):
    n=R.randrange(1,5)
    F=[tuple(R.choice([-1,1])*R.randrange(1,n+1) for _ in range(R.randrange(1,4))) for _ in range(R.randrange(1,7))]
    B=[tuple((1 if z>0 else -1)*(abs(z)+n) for z in c) for c in php(3,2)]
    y=n+7
    D=[(-y,)+c for c in F]+[(y,)+c for c in B]
    for bits in product([False,True],repeat=y):
        env={i+1:b for i,b in enumerate(bits)}
        actual=eval_cnf(D,env)
        assert actual==(env[y] and eval_cnf(F,env))
        if actual:assert eval_cnf(F,env)
        checks+=1
# Synthetic finite witness/proof information-profile transport check.
# Programs indexed by length code + time log; both directions have a fixed constant factor.
profile_checks=0
for _ in range(2000):
    l=R.randrange(1,10000)
    e=R.randrange(1,10)
    shift=R.randrange(1,20)
    k=R.randrange(1,10)
    original=shift+e*(l.bit_length())
    transformed=original+shift+k*(original+1)
    assert transformed <= (k+3)*(original+shift+1)
    profile_checks+=1
print(f"selector CNF exact assignment checks: {checks}; toy information-bound controls: {profile_checks}")
