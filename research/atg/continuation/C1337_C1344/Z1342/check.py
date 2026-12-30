#!/usr/bin/env python3
from itertools import product
# Finite mixed-family patch control. Two hard families, two indices, keys
# may collide. Easy challenge keys always covered by fixed procedure,
# record-only challenges are always lawful. Every failed hard key must
# consume a fresh family/index pair.
checks=0
for keys in product(range(3), repeat=4):
  for valid in range(8):
    for easy in range(8):
      for order in product(range(4),repeat=3):
        table=set()
        seen=set()
        for _ in range(5):
          failures=[i for i in order if valid>>keys[i]&1
                    and not easy>>keys[i]&1 and keys[i] not in table]
          if not failures:
            break
          i=failures[0]
          assert i not in seen
          seen.add(i)
          table.add(keys[i])
          assert all(keys[j] in table for j in seen)
        else:
          raise AssertionError('5 new pairs among 4 indices')
        checks+=1
# Deterministic genuine status makes a witnessed YES transfer to any
# independently selected genuine record on the same raw key.
status=0
for a,b in product((False,True),repeat=2):
    if a!=b: continue
    for recovered in (False,True):
      if recovered and not b: continue
      assert not recovered or a
      status+=1
print(f'{checks} mixed patch controls; {status} deterministic genuine-status controls')
