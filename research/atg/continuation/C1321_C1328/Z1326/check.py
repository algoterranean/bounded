#!/usr/bin/env python3
from itertools import product
# Exhaust all 3-query toy cached schedules, two raw keys and two
# potential marked witnesses. Menus are precomputed at first occurrence.
cases = compatible = 0
for keys in product(range(2), repeat=3):
  for actual in product(range(2), repeat=3):
    for val in product((False,True), repeat=4):
      valid=lambda f,w: val[2*f+w]
      for masks in product(range(4),repeat=2):
        menu=lambda f: [w for w in range(2) if masks[f]>>w&1]
        table={}
        first={}
        for i,(f,w) in enumerate(zip(keys,actual)):
          if f not in table:
            first[f]=i
            candidates=[w]+menu(f)
            table[f]=next((v for v in candidates if valid(f,v)),None)
        failure=next((i for i,(f,w) in enumerate(zip(keys,actual))
                     if table[f] is None and valid(f,w)),None)
        cases+=1
        # Source-slice coverage is required for actual first upgrade only.
        if failure is not None:
          f=keys[failure]
          assert first[f]<failure
          assert not any(valid(f,w) for w in menu(f))
          assert valid(f,actual[failure])
          continue
        compatible+=1
        assert all(table[f] is not None or not valid(f,w)
                   for f,w in zip(keys,actual))
print(f'{cases} finite schedules; {compatible} compatible (no actual first upgrade); {cases-compatible} uncovered earliest-upgrade cases')
