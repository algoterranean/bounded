"""Exhaustive finite candidate-label triage on literal historical prefix CNFs.
The predicate and candidate labels are explicit paid finite tables; these
are not a model-construction experiment or a general circuit solver."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3473_C3480/R3477'))
from producer import N,mark
def bits(x,w):return tuple((x>>i)&1 for i in range(w))
def prefix(w,p,z):
    n=1<<w
    F=[tuple((i,not v)for i,v in enumerate(bits(x,w))) for x in range(n) if not (p>>x)&1]
    if z<n:
        b=bits(z,w)
        for i in range(w):
            if not b[i]:
                F.append(((i,False),)+tuple((j,not b[j])for j in range(i+1,w)))
        F.append(tuple((i,not v)for i,v in enumerate(b)))
    F.extend(((i,False),(i,True))for i in range(w))
    return bytes(mark(N.encode_formula(F)))

def search(f,l,r):
    assert f(l)==0 and f(r)==1
    visited={l,r}
    while l+1<r:
        m=(l+r)//2;visited.add(m)
        if f(m):r=m
        else:l=m
    assert f(l)==0 and f(l+1)==1
    return l, visited

rows=rawcount=rawbits=0
total=wrong0=wrong1=pair=pairyes=pairno=hits=missvis=0
for w in (1,2,3):
    n=1<<w
    for p in range(1,1<<n): # nonempty ambient relation
        codes=[prefix(w,p,z) for z in range(n+1)]
        assert len(set(codes))==n+1  # different literal prefix queries
        sol=[]
        for z,F in enumerate(codes):
            valid=tuple(x for x in range(n) if N.raw_verify(F[:-1],bits(x,w)))
            assert valid==tuple(x for x in range(z) if (p>>x)&1)
            sol.append(valid);rows+=n;rawcount+=1;rawbits+=len(F)
        for mask in range(1<<(n+1)):
            # The lookup circuit can be synthesized as OR of equality terms
            # on raw padded formula bits, paid size O(n * max raw length).
            # Here only the exact finite evaluation table is materialized.
            table={F:(mask>>z)&1 for z,F in enumerate(codes)}
            f=lambda z:table[codes[z]]
            total+=1
            if f(0):
                assert not sol[0];wrong0+=1
            elif not f(n):
                assert sol[n];wrong1+=1
            else:
                q,seen=search(f,0,n)
                if (p>>q)&1:
                    hits+=1
                    assert q in sol[q+1] and q not in sol[q]
                else:
                    pair+=1
                    assert sol[q]==sol[q+1]  # full actual Val sets equal
                    assert f(q)==0 and f(q+1)==1
                    if sol[q]:pairyes+=1 # lower query mislabeled
                    else:pairno+=1       # upper query mislabeled
                    if all(not ((p>>x)&1) for x in seen if x<n):
                        missvis+=1
assert total==wrong0+wrong1+pair+hits and pair==pairyes+pairno
print('literal raw prefixes',rawcount,'native Val checks',rows,'physical bits',rawbits)
print('candidate label tables',total,'empty wrong',wrong0,'full wrong',wrong1,
      'equivalent opposite-label pair',pair,'both SAT',pairyes,'both UNSAT',pairno,
      'actual witness edge',hits,'pair all visited avoid witness',missvis)
