"""Independent actual literal regeneration controls, not compact native self-compiler."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import *
def digest(x):return sha256(bytes(x)).hexdigest()
pool=[enc([[(0,b)]]) for b in (0,1)]
# Toy fixed source reads literal code count, then actual complete prior Q.
# Two finite keys; not universally winning. It promotes until both covered.
def W1(E,u):
    q=E.index(0);b=q%2
    return pool[b],Q.mark((b,))
def W2(E,u,F,z,ep):
    c=Q.decode(E,F,u,z,ep);assert c.yes
    b=Q.unmark(c.assignment)[0]^1
    return pool[b],Q.mark((b,))
def stage(A):
    E,ep,u=compile_portfolio(A);qs=[];bits=0
    F,w=W1(E,u)
    for i in range(2):
        z,hit,t=run_portfolio(E,ep,u,A,F)
        ok=Q.qcheck(E,u,F,w,z,ep)
        qs.append((digest(F),digest(w),digest(z),t,ok));bits+=len(z)
        if not ok:
            assert hit is None and Q.val(F,w)
            return tuple(Q.unmark(w)),(digest(E),digest(u),tuple(qs),bits)
        if i==0:F,w=W2(E,u,F,z,ep)
    return None,(digest(E),digest(u),tuple(qs),bits)
def regenerate(n):
    if n==0:return (),()
    A,old=regenerate(n-1)
    a,new=stage(A)
    return (A if a is None else A+(a,)),old+(new,)
# No stored serialized code or Q supplied to regen(n). Rebuild earlier
# literal candidates and replay every actual first-terminal/clock packet.
A=();base=[]
for i in range(3):
    a,s=stage(A);base.append(s)
    if a is not None:A=A+(a,)
assert set(A)=={(0,),(1,)}
Ar,sr=regenerate(3)
assert Ar==A and sr==tuple(base)
qcount=sum(len(s[2]) for s in base)
qb=sum(s[3] for s in base)
print('actual W-dependent prior Q regenerated from index',3,'portfolio words',len(A),'distinct full Q',qcount,'bits',qb,'including independent repeats',2*qb,flush=True)
# Actual cross-Val of the exact generated witness list. Row order by
# generated words; new row invalidates every older literal witness.
F=[pool[w[0]] for w in A]
V=[[int(Q.val(f,Q.mark(w))) for w in A] for f in F]
assert V==[[1,0],[0,1]]
print('actual regenerated triangular witness matrix',V,flush=True)
# Exact Boolean degree tests on actual forced-world rows at various widths.
# Encode each restart index as actual b-bit assignment; actual CNF forces
# that word. Each row has exactly one good column, polynomial degree b.
def mobius(vals,b):
    t=list(vals)
    for i in range(b):
        for x in range(1<<b):
            if x&(1<<i):t[x]-=t[x^(1<<i)]
    return t
checks=0
for b in range(1,6):
    ws=[tuple((j>>i)&1 for i in range(b)) for j in range(1<<b)]
    for j,w in enumerate(ws):
        f=enc([[(i,v)] for i,v in enumerate(w)])
        vals=[int(Q.val(f,Q.mark(v))) for v in ws]
        coeff=mobius(vals,b);assert abs(coeff[-1])==1
        for k in range(1<<b):
            assert vals[k]==sum(coeff[t] for t in range(1<<b) if t&k==t)
            checks+=1
print('actual raw index-polynomial degree tight Val cells',checks,'widths 1..5',flush=True)
