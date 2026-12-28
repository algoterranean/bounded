from itertools import product

def q(yes, valid, witness):
    return witness if yes else not valid

cells = 0
paths = 0
for first_valid in (0,1):
    assert q(first_valid, first_valid, first_valid)
    for key_same, candidate, old_yes, old_sup in product((0,1), repeat=4):
        old_pass = q(old_yes,candidate,old_sup)
        new_yes = first_valid if key_same else old_yes
        new_sup = first_valid if key_same else old_sup
        upgrade = key_same and not first_valid and candidate
        if old_pass:
            assert (not q(new_yes,candidate,new_sup)) == bool(upgrade)
            if upgrade:
                assert old_yes and old_sup
        cells += 1
    for suffix in product(range(16),repeat=3):
        steps = [tuple((v>>i)&1 for i in range(4)) for v in suffix]
        if not all(q(old_yes,candidate,old_sup) for same,candidate,old_yes,old_sup in steps):
            continue
        upgraded = False
        lifted = True
        for same,candidate,old_yes,old_sup in steps:
            upgraded |= bool(same and not first_valid and candidate)
            lifted &= q(first_valid if same else old_yes,candidate,first_valid if same else old_sup)
        assert lifted == (not upgraded)
        paths += 1
print(f'{cells} lift cells; {paths} successful old length-3 suffix paths; all passed')
