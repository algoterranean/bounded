from pathlib import Path
from fractions import Fraction as F
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
# Finite actual Val nested columns, not actual Kt programs; actual forced raw
# has one witness, independently verify valid and invalid output choices.
N=256
raw={n:P.enc((((0,n%2),),)) for n in range(1,N+1)}
rows={}
tests=0
for c in range(1,12):
    hit=set()
    for n in raw:
        w=Q.mark((n%2 if n<=2**c else 1-n%2,))
        h=Q.val(raw[n],w)
        assert h==(n<=2**c);tests+=1
        if h:hit.add(n)
    rows[c]=hit
    if c>1:assert rows[c-1]<=hit
# computable exact finite diagnostic modulus and dummy-weight mixture
pi={c:F(1,2**c*(1+len(B))) for c,B in rows.items()}
E=sum(pi[c]*len(B) for c,B in rows.items())
E2=sum(sum(pi[c] for c,B in rows.items() if n in B) for n in raw)
assert E==E2<=1
for c,B in rows.items():assert len(B)<=1/pi[c]
# polynomial-tail telescoping exact; lower bounds for selected row.
tails=0
for c in range(1,200):
    tail=sum(F(1,j*(j+1)) for j in range(c,200))
    assert tail==F(1,c)-F(1,200);tails+=1
# paid sparse threshold stage: select later than every existing first c_i row,
# test actual finite guard. Geometric distribution tail <=2^-i.
old=0;agg=F(0);selections=[]
for i in range(1,15):
    threshold=2**i
    n=max(old+1,threshold+1)
    old=n;selections.append(n)
    assert n>threshold
    agg+=F(1,2**i)
assert agg<1
print('actual nested Val checks',tests,'expectation interchange exact',E==E2,'telescoping',tails,'sparse stages',len(selections))
