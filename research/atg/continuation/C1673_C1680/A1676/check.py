#!/usr/bin/env python3
# Arithmetic exponent controls without allocating gigantic orbit words.
# A lower bound on log_2 n is 2^i * log_2 m; compare upper log-radius
# exponent estimates symbolically. Exact integer comparison uses m^a.
from fractions import Fraction
D=5
tests=0
for m in range(2,40):
    for j in range(1,8):
        for eps in [Fraction(1,2),Fraction(1,4),Fraction(1,8)]:
            # D<=m^3, so (Dm)^j <= m^(4j).
            # n >= m^(2^i), so (Dm)^j <= n^(eps/2)
            # when 4j <= 2^i eps/2.
            assert D*m <= m**4
            for i in range(1,13):
                if 4*j <= (2**i)*eps/2:
                    assert (D*m)**j <= m**(4*j)
                    assert Fraction(4*j)<=Fraction(2**i)*eps/2
                    tests+=1
# Each earlier valid NO becomes a failed Q for a new valid challenge,
# while no valid same-verdict alternative can pass.
rows=0
for old_yes in [False,True]:
    for new_yes in [False,True]:
        for old_val in [False,True]:
            for new_val in [False,True]:
                for stored in [False,True]:
                    old_q = stored if old_yes else not old_val
                    new_q = stored if new_yes else not new_val
                    if old_q and not old_yes and (old_yes==new_yes) and new_val:
                        assert not new_q
                    rows+=1
print(f'{tests} symbolic exponent comparisons; {rows} local Q truth rows')
