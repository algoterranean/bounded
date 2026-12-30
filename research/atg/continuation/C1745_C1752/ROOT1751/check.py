from itertools import product

# Exhaustively test the abstract truth table of three input keys, two menu keys,
# and arbitrary binary certificate existence relation (one direction sound).
# Finite abstraction, not an asymptotic complexity verification.
checked = covers = failures = 0
for sf in product((0,1), repeat=3):
    for sg in product((0,1), repeat=2):
        for mask in range(64):
            r = [[(mask >> (i*2+j)) & 1 for j in range(2)] for i in range(3)]
            if any(r[i][j] and sf[i] and not sg[j] for i in range(3) for j in range(2)):
                continue
            for menu in product((0,1), repeat=2):
                advice = [j for j in range(2) if menu[j] and not sg[j]]
                acc = [any(r[i][j] for j in advice) for i in range(3)]
                assert all(not (sf[i] and acc[i]) for i in range(3))
                cover = all(sf[i] or any(menu[j] and r[i][j] and (not sg[j] or sf[i]) for j in range(2)) for i in range(3))
                if cover:
                    assert acc == [not x for x in sf]
                    covers += 1
                else:
                    assert acc != [not x for x in sf]
                    failures += 1
                checked += 1
print(f"sound finite advice cases={checked}; exact covered={covers}; missing coverage={failures}")
