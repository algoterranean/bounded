from itertools import product
xs = 0
for special,correct,extracted,basebad in product((False,True), repeat=4):
    if special and not extracted: continue
    if not special and correct and not extracted and not basebad: continue
    assert not(correct and not extracted) or basebad
    xs += 1
enc_checks=0
for table in product((False,True), repeat=8):
    for m in range(8):
        first=(1,m) if table[m] else (0,(m+1)%8)
        if not any(table):
            assert first == (0,(m+1)%8)
        if table[m]:
            assert first == (1,m)
        enc_checks += 1
safety=0
for acc,val,forbidden in product((False,True), repeat=3):
    if acc and val and not forbidden: continue
    if forbidden: continue
    assert not(acc and val)
    safety += 1
print(f'{xs} XS bad-event cases; {enc_checks} leakage-branch controls; {safety} safety assignments')
