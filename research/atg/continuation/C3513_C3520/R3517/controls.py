"""Finite literal raw CNF prefix-existence and boundary controls.
Explicit predicate tables are paid data, not general NP oracle simulation."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3473_C3480/R3477'))
from producer import N, mark

def boundary(f,l,r):
    assert l<r and not f(l) and f(r)
    count=0
    while l+1<r:
        m=(l+r)//2
        count+=1
        if f(m):r=m
        else:l=m
    assert not f(l) and f(l+1)
    return l,count

def bits(x,w):return tuple((x>>i)&1 for i in range(w))
def prefix(w,p,z):
    n=1<<w
    # All rejected rows of the explicit paid predicate table.
    F=[tuple((i,not v)for i,v in enumerate(bits(x,w))) for x in range(n) if not (p>>x)&1]
    # Literal unsigned comparison via at most w+1 prefix clauses.
    if z<n:
        b=bits(z,w)
        for i in range(w):
            if not b[i]:
                # not (same higher prefix and x_i=1)
                F.append(((i,False),)+tuple((j,not b[j])for j in range(i+1,w)))
        F.append(tuple((i,not v)for i,v in enumerate(b))) # no equality
    # Explicitly retain all dimensions even with no rejecting rows.
    F.extend(((i,False),(i,True)) for i in range(w))
    return mark(N.encode_formula(F))

edgecases=0;maxcalls=0
for n in range(2,14):
    for mid in product((False,True),repeat=n-2):
        t=(False,)+mid+(True,)
        q,c=boundary(t.__getitem__,0,n-1)
        assert not t[q] and t[q+1]
        assert c<=(n-2).bit_length()
        edgecases+=1;maxcalls=max(maxcalls,c)
print('nonmonotone endpoint cases',edgecases,'max midpoint calls',maxcalls)
fixtures=vals=accepts=least=totalbits=0
for w in (1,2,3):
    n=1<<w
    for p in range(1<<n):
        truth=[]
        for z in range(n+1):
            raw=prefix(w,p,z)
            got=[]
            for x in range(n):
                ok=N.raw_verify(raw[:-1],bits(x,w))
                assert ok==bool((p>>x)&1 and x<z)
                if ok: got.append(x);accepts+=1
                vals+=1
            truth.append(bool(got))
            totalbits+=len(raw);fixtures+=1
        if p:
            q,c=boundary(truth.__getitem__,0,n)
            assert q==(p&-p).bit_length()-1
            assert c<=w
            least+=1
print('actual raw prefixes',fixtures,'raw Val rows',vals,'accepted',accepts,
      'least-witness recoveries',least,'physical raw bits',totalbits)
# Binary search costs length, not numeric magnitude or truth-table volume.
for w in (16,128,1024,4096):
    U=(1<<w)-1;q=(1<<(w-1))+17
    got,c=boundary(lambda z:z>q,0,U+1)
    assert got==q and c==w
print('large synthetic numerical windows',4,'max binary width',4096,'max midpoint calls',4096)
