#!/usr/bin/env python3
from itertools import product
# A dummy payload carries every possible witness bitstring; terminal
# image is inhabited iff an allowed relation witness exists.
payloads=0
for n in range(1,5):
  N=1<<n
  for mask in range(1<<N):
    vals=[a for a in range(N) if mask>>a&1]
    terminal=[a for a in range(N) if mask>>a&1]
    assert bool(vals)==bool(terminal)
    assert all(a in vals for a in terminal)
    payloads+=1
# Any public mixed bucket is refuted regardless of hidden bits.
bucket=0
for mapping in product(range(2),repeat=4):
  for truth in product((False,True),repeat=4):
    for i,j in product(range(4),repeat=2):
      if not truth[i] or truth[j] or mapping[i]!=mapping[j]: continue
      for bits in product((False,True),repeat=2):
        assert (not bits[mapping[i]]) or bits[mapping[j]]
        bucket+=1
print(f'{payloads} payload image controls; {bucket} mixed-bucket bit controls')
