from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,val
# Deliberately insecure total search and public syntactic validity.
def raw(F):return mark(N.encode_formula(F))
def keyvalid(q):return q%2==0
def token(q,F,z):
    p=bytes(F)
    # Public message tag only (toy deliberately rebindable).
    return keyvalid(q) and z==(q^73, sum((i+1)*x for i,x in enumerate(p))%256)
def bad(q,b):return (not keyvalid(q)) and b==q
def selector(q,F):
    return (0,(q^73,sum((i+1)*x for i,x in enumerate(bytes(F)))%256)) if keyvalid(q) else (1,q)
nval=total=neg=retag=0
for s in (False,True):
    F=raw([[(0,s)]])
    U=raw([[(0,False)],[(0,True)]])
    assert val(F,mark((int(s),)))
    assert not any(val(U,mark(w)) for w in product((0,1),repeat=1))
    nval+=3
    for q in range(256):
        tag,z=selector(q,F)
        assert (tag==0 and token(q,F,z)) or (tag==1 and bad(q,z))
        total+=1
        if keyvalid(q):
            tag,a=selector(q,U);assert tag==0 and token(q,U,a)
            neg+=1
            b=(a[0],sum((i+1)*x for i,x in enumerate(bytes(F)))%256)
            assert token(q,F,b) and val(F,mark((int(s),)))
            retag+=1
print('actual marked Val checks',nval,'total tagged selector',total,'actual-token UNSAT',neg,'rebind-to-SAT conflict',retag)
