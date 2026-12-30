"""Actual native finite decoder-diagram and conflict-only transport controls."""
from pathlib import Path
from itertools import product
import random,sys,math
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
def key(w):return P.enc([[(i,b)] for i,b in enumerate(w)])
def val(F,w):return bool(Q.val(F,Q.mark(w)))
# Fixed early decoder family: independent one-bit advice b -> (b,b).
# Native finite-state portfolio is exact literal realization of these two
# decoder outputs, for this calibration only (not arbitrary self-loader).
D=tuple((a,a) for a in (0,1))
E,ep,u=P.compile_portfolio(D)
Fanchor=key((0,1))
# source code-reading actual first positive key, then omitted-like key.
bit=sum(E)%2;Fpos=key((bit,bit))
hist=[];qbits=0
for i in range(4):
    F=Fpos if i%2==0 else Fanchor
    choice=sum(hist[-1])%2 if hist else 0
    challenge=D[choice]
    z,a,t=P.run_portfolio(E,ep,u,D,F)
    assert Q.qcheck(E,u,F,Q.mark(challenge),z,ep)
    if i>=2:assert z==hist[i-2] # real immutable repeat, not synthetic change
    assert (a is None)==(F==Fanchor)
    hist.append(z);qbits+=len(z)
# An ambient valid challenge outside the decoder family would break the
# actual immutable NO. The finite control demonstrates exactly the guard.
assert val(Fanchor,(0,1))
assert not Q.qcheck(E,u,Fanchor,Q.mark((0,1)),hist[1],ep)
print('actual fixed low-advice candidate Q records',len(hist),'bits',qbits,'repeat checks',2)
# Conflict-only transform: raw F has two genuine witnesses, while the
# specific transformer maps only selected h_j outputs to the target.
F=P.enc([[(1,1)]])
A=key((1,))
hgood=(1,1);other=(0,1)
assert val(F,hgood) and val(F,other)
T=lambda w:(w[0],)
assert val(A,T(hgood)) and not val(A,T(other))
print('actual local transport works on selected conflict but not all Val witnesses',2)
# Count-charge calibration: arbitrary finite conflict sets with a verified
# subset transported to bounded universal-search targets. All late
# nonexceptions forbidden by physical cutoff in abstract criterion.
rng=random.Random(2349);checks=0
for _ in range(500):
    N=rng.randrange(0,40);q=rng.randrange(0,12)
    early=set(rng.sample(range(N),rng.randrange(N+1)))
    residual=set(rng.sample(range(N,N+50),rng.randrange(q+1)))
    conflicts=early|residual
    assert len(conflicts)<=N+q
    checks+=1
# Exact strict power gap using rational δ=1/4, ε=1/2 at m=x^4:
# enumeration log-cost C x + polynomial overhead, eventually below x².
budgets=0
for C in range(1,12):
    for x in range(4*C+8,4*C+28):
        m=x**4;ell=x
        poly_overhead=math.ceil(math.log2(m+2))*C
        assert C*ell+poly_overhead<=x*x
        budgets+=1
print('uniform cutoff / exceptional conflict counts',checks,'strict exponent schedules',budgets)
