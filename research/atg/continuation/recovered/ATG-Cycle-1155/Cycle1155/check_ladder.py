from random import Random
from fractions import Fraction
R=Random(1155)
def tree(depth):
    if depth==0: return (R.randrange(1,12),None,None)
    l,r=tree(depth-1),tree(depth-1)
    cap=(l[0]+r[0]+10)**2
    return (R.randrange(1,cap+1),l,r)
def crossing(t,T):
    assert t[0]>T
    s,l,r=t
    assert l is not None
    if l[0]>T:return crossing(l,T)
    if r[0]>T:return crossing(r,T)
    return s
nc=0
for _ in range(400):
    v=tree(R.randrange(2,6))
    for T in [12,20,50,100,1000,10**4]:
        if v[0]>T:
            s=crossing(v,T)
            assert T<s<=(2*T+10)**2
            nc+=1
# Fixed constants; use exact exponents of S rather than large powers.
ne=0
for c in range(1,9): # EF polynomial overhead
    for b in range(1,9): # restriction spectrum overhead
        for d in range(1,9): # FDP exponent
            alpha=Fraction(1,4*c)
            for step in range(1,17):
                beta=alpha/Fraction(16*c*b)
                q=alpha/Fraction(4*c)
                L_upper=b*beta
                assert L_upper<q
                assert c*max(q,L_upper)<alpha
                alpha_next=beta/Fraction(4*d)
                assert d*alpha_next<min(q,beta)
                assert 0<alpha_next<alpha
                alpha=alpha_next
                ne+=1
print(f"restriction tree threshold checks: {nc}; exponent budget checks: {ne}")
