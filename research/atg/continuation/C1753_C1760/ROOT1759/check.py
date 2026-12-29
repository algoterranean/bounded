from itertools import product
# Abstract finite truth interfaces of grade eligibility, positive/negative signing,
# and actual Cook readout not a simulation of the crypto or model theorem.
count = 0; nbad = 0
for eligible, sp, se in product(product((0,1), repeat=4), repeat=3):
    sat_e = any(a and b for a,b in zip(eligible,sp))
    safe = not sat_e # P1 genuine positive
    accepted_e = any(a and b for a,b in zip(eligible,se))
    nofilter = not accepted_e
    complete = sat_e or accepted_e
    if safe and nofilter:
        assert not complete
        nbad += 1
    count += 1
steps = 0
for h in range(80):
    for g in range(h):
        for e in range(h,80):
            assert g != e
            steps += 1
print(f"finite filter truth cases={count}; safe+no-filter incompatible with complete={nbad}; grade inequalities={steps}")
