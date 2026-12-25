#!/usr/bin/env python3
"""Standard bit-packing comparison for actual Pstar694 source recurrence."""
from check_stream606 import mark,unmark,cnf,pair,V
J='000010100101001';u=sum(int(b)<<i for i,b in enumerate(J))
for x in range(65):
    j=x.bit_length();n=15*j;F=0
    for _ in range(j):F=(F<<15)+u
    if not j: p=2;raw=''
    else:
        p=(1<<n)-1+(F<<(n+1))+(1<<(2*n+1))+(1<<(2*n+2))
        raw=cnf([[1]]*j)
    a='1' if j else ''
    assert V(raw,a) and p==mark(pair(raw,a))
    assert unmark(p)==pair(raw,a)
    assert p < 1<<(32*(x+255).bit_length())
print('R694 Pstar: 65 reference recurrence/marker comparisons, native verifier passed.')
