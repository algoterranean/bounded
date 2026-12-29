from fractions import Fraction
checks = 0
for k in range(2,8):
    for r in range(1,9):
        for b in range(2,11):
            L=[b**(k*(2*k)**i) for i in range(r+1)] if (2*k)**r<300 else None
            # Check via exact integer exponent identities, without enormous powers.
            E=[k*(2*k)**i for i in range(r+1)]
            G=[(2*k)**i for i in range(r)]
            for i in range(r):
                assert k*G[i]==E[i]
                if i: assert G[i]==2*E[i-1]
                assert E[i+1]==(2*k)*E[i]
                checks+=1
            if L is not None:
                for i in range(1,r):
                    assert b**G[i]==L[i-1]**2
                checks+=r
print("exact exponent and perfect-root stage checks",checks)
count=0
for a in range(4,30):
    for b in range(4,30):
        eta0,eta1=Fraction(1,2**a),Fraction(1,2**b)
        assert Fraction(1,4)-eta0/2-eta1>0
        count+=1
print("two-stage positive survival budgets",count)
