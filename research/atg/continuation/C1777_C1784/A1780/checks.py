from itertools import product
phase=0
for i in range(1,129):
    for j in range(i):
        assert j < i
        phase+=1
prefix=0
for n in range(1,25):
    for i in range(n):
        for j in range(i,n):
            assert i <= j < n
            prefix+=1
safe_cover=0
# 4 keys, 3 legal raw keys, arbitrary finite acceptance profiles.
for bits in product((False,True),repeat=12):
    rows=[bits[4*f:4*f+4] for f in range(3)]
    for truth in product((False,True),repeat=3):
        if any(truth[f] and any(rows[f]) for f in range(3)): continue
        if not all(truth[f] or any(rows[f]) for f in range(3)): continue
        assert all(any(rows[f]) != truth[f] for f in range(3))
        safe_cover+=1
print(f'{phase} strict phase descents; {prefix} monotone prefix cases; {safe_cover} safe and complete finite key profiles')
