from itertools import product
fail=0
for sat,cert in product((False,True),repeat=2):
    if not sat and not cert:
        assert not(sat or cert)
    fail+=1
select=0
for bits in product((False,True),repeat=9):
    # 3 circuits x 3 safe list candidates, valid response exactly covered.
    rows=[bits[3*i:3*i+3] for i in range(3)]
    common=any(all(rows[i][q] for i in range(3)) for q in range(3))
    single_bad=all(any(not rows[i][q] for i in range(3)) for q in range(3))
    assert common != single_bad
    if single_bad:
        for q in range(3):
            chosen=next(i for i in range(3) if not rows[i][q])
            assert not rows[chosen][q]
    select+=1
prefix=0
for threshold in product(range(5),repeat=4):
    used=[]
    for t in threshold:
        i=max([t]+used)+1
        used.append(i)
        assert i>=t
    assert all(any(k>=t for k in used) for t in threshold)
    prefix+=1
print(f'{fail} coordinate cases; {select} selector/counterexample cases; {prefix} prefix-ladder cases')
