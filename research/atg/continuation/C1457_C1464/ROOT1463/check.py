from itertools import product
from math import gcd
idempotents = 0
local_gate_controls = 0
for p in (2,3,5,7,11,13):
    for h in (1,2,3):
        q=p**h
        bits=[x for x in range(q) if x*(x-1)%q==0]
        assert bits==[0,1]
        idempotents+=q
        for x,y,z in product(bits, repeat=3):
            assert ((z-x*y)%q==0) == (z==x*y)
            assert ((z+x-1)%q==0) == (z==1-x)
            local_gate_controls+=2
# finite flattened Skolem consistency example: s(a), s(s(a)) and repeated call
for a,b,c,d in product(range(5),repeat=4):
    calls=[(a,b),(b,c),(a,d)]
    consistent=all(x!=y or u==v for x,u in calls for y,v in calls)
    if consistent:
        s=dict(calls)
        assert s[a]==b and s[s[a]]==c and s[a]==d
    else:
        assert any(x==y and u!=v for x,u in calls for y,v in calls)
print(f'{idempotents} prime-power idempotent residues; {local_gate_controls} local gate checks; 625 finite Skolem consistency controls')
