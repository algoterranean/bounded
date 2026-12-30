"""Finite controls for safe packed menus, noncoverage and capped-size overhead.
Not an internal model or compactness/recursive-saturation formalization.
"""
from itertools import combinations

# Finite analog of an external increasing cover; for each proper finite prefix
# and arbitrary gaps, explicitly pack only listed old entries and find a common
# missed negative distinct from previously covered keys.
menus=misses=0
for n in range(2,12):
    negatives=set(range(n)); positives=set(range(n,n+3))
    entries=[set(range(i+1)) for i in range(n)]
    for k in range(1,n):
        for req in combinations(range(n-1),k):
            p=[entries[req[0]]]*(max(req)+1)
            for j in req:p[j]=entries[j]
            covered=set().union(*p)
            assert not covered&positives
            x=n-1
            assert x in negatives and all(x not in row for row in p)
            for i in req: assert entries[i] <= covered
            assert covered==set(range(max(req)+1))
            menus+=1;misses+=len(p)

# Universal polynomial-overhead cap, using a deliberately loose constant.
# Test original capped size at its maximum, new packed record length upper
# bound C*(P+F+L+2)^C, and a polynomial unary new-degree magnitude.
caps=0
for P in range(1,13):
    for F in range(0,13):
        b=F+2
        for d in range(1,P+1):
            L=b**d
            for C in range(1,5):
                Cnew=2*C+5
                new_degree=Cnew*(P+2)**2
                new_size=C*(P+F+L+2)**C
                # avoid materializing large exponent unless comparison close
                if new_degree*(b.bit_length()-1) < new_size.bit_length():
                    assert new_size <= b**new_degree
                else:
                    assert new_size < 2**(new_degree*(b.bit_length()-1)) <= b**new_degree
                caps+=1
print(f'{menus} packed finite menus; {misses} table-entry miss checks; {caps} cap-overhead checks')
