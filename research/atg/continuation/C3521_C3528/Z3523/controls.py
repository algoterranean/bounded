"""Actual native expanded payloads, not a host substitute for O's physical loader."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/A3326'))
import interp as I
N=I.N
cases=rows=bits=terminals=0
for q,mode in product(range(1,7),range(4)):
    rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
        for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
    E=N.serialize(rs,q,2)
    p=N.parse(E,2);assert p is not None
    assert p[0]==q and list(p[1])==rs
    actual=I.expanded(E);assert actual[0]==2
    payload=actual[1:]
    length=sum(16+2*(r.dest if r.dest<q else 0) for r in rs)
    assert length==len(payload)<=36*q*(16+2*q)
    index=1
    for bit in payload:index=2*index+bit
    assert index.bit_length()==length+1
    start=0
    for r in rs:
        z=r.dest;d=z if z<q else 0
        L=16+2*d
        for j in range(L):
            expected=(j==0 and z==q+1) or (j==1 and z==q) or any(j==3+2*i for i in range(d)) or j==2+2*d
            if 4+2*d<=j:
                k=j-(4+2*d);expected=(r.actions[k//2]//2 if k%2==0 else r.actions[k//2]%2)==1
            assert payload[start+j]==expected
            assert bool((index>>(length-1-start-j))&1)==expected
            bits+=1
        start+=L;rows+=1;terminals+=z>=q
    assert start==length
    assert tuple(int(x) for x in bin(index)[3:])==payload
    cases+=1
print("actual native static codes",cases,"expanded rows",rows,"terminal rows",terminals,"exact physical payload/marked index bit checks",bits)
