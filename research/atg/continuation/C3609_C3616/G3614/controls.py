"""Finite differential control of the exact physical halving selector.

The Lean selector is intrinsic formed (not extracted Python). Test every
possible nonmonotone truth pattern on all small binary halving chains, plus
fixed arithmetic predicates with variable free parameters.
"""
from itertools import product

def choose_boundary(x,p):
    assert p(0) and not p(x)
    i=next(i for i in range(x.bit_length()+1) if p(x>>i))
    assert i>0
    b=x>>(i-1)
    assert not p(b) and p(b>>1)
    return i,b

patterns=multi=arith=0
for x in range(1,256):
    chain=[x>>i for i in range(x.bit_length()+1)]
    assert chain[-1]==0 and len(chain)==len(set(chain))
    for mid in product((False,True),repeat=len(chain)-2):
        truth=dict(zip(chain,(False,*mid,True)))
        i,b=choose_boundary(x,truth.__getitem__)
        assert chain[i-1]==b
        patterns+=1
        multi+=sum((not truth[a]) and truth[c] for a,c in zip(chain,chain[1:]))>1
for x in range(1,4097):
    for m in (2,3,5,7,11,13):
        for a in (0,1,m-1):
            def p(v,m=m,a=a):return v==0 or (v+a)%m==0
            if p(0) and not p(x):
                choose_boundary(x,p);arith+=1
print("arbitrary truth-table halving boundaries",patterns,"nonunique transition patterns",multi,
      "parameterized arithmetic predicate boundaries",arith)
