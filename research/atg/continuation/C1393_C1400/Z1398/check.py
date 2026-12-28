#!/usr/bin/env python3
from itertools import product
# Toy dual table: types 0 unextendibly negative, 1 already witnessed,
# 2 extendibly positive. A source-congruent challenge key depends only
# on the prior semantic verdict sequence, not code/table bytes.
cases=patches=extensions=0
for typ in product(range(3),repeat=3):
  for t in product(range(3),repeat=7):
    table=set()
    witnessed={i for i,x in enumerate(typ) if x==1}
    old_prefix=0
    repairs=0
    while True:
      hist=[]; bad=None
      for j in range(3):
        idx=(1<<j)-1+sum(bit<<i for i,bit in enumerate(hist))
        f=t[idx]
        no=f in table
        if no:
          assert typ[f]==0
          hist.append(1)
        elif f in witnessed:
          hist.append(0)
        elif typ[f]==2:
          witnessed.add(f);extensions+=1
          hist.append(0)
        else:
          assert typ[f]==0
          bad=f; break
      if bad is None:
        assert len(hist)==3
        break
      assert len(hist)>=old_prefix
      old_prefix=len(hist)+1
      table.add(bad);repairs+=1
      assert repairs<=3
    cases+=1;patches+=repairs
# Frozen wrapper formula: old NO cannot flip; added negative alias safe.
polarity=0
for truth,old_no,mark in product((False,True),repeat=3):
  if truth and (old_no or mark): continue
  new_no=old_no or mark
  assert not old_no or new_no
  assert not truth or not new_no
  polarity+=1
print(f'{cases} adaptive congruent-prefix controls; {patches} stable NO repairs; {extensions} witness additions; {polarity} frozen-polarity controls')
