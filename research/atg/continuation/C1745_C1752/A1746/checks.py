from itertools import product
cases=0
for d,s,x,r in product((False,True), repeat=4):
    compressed=d and s and x
    full=compressed and r
    if d and s and x and not r:
        assert compressed and not full
    cases+=1
advantages=0
for den in range(1,65):
    for real in range(den+1):
        for fake in range(real):
            assert real + den-fake > den
            advantages+=1
rank_cases=0
for n in range(2,17):
    for exponent in range(1,8):
        length=(n+2)**exponent
        assert any(length<=(n+2)**R for R in range(1,9))
        rank_cases+=1
print(f'{cases} digest/opening cases, {advantages} distinguishing probability numerator cases, {rank_cases} fixed-rank family bounds')
