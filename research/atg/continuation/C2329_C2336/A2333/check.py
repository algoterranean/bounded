"""Actual two-branch native compiler; hybrid global repair control."""
from itertools import product
import hybrid as H
Q=H.Q
P=((0,1),(1,0))
B=1
E,ep,u,A,L=H.compile_hybrid(P,B)
def key(w):return H.enc([[(i,b)] for i,b in enumerate(w)])
def valid(F,w):return bool(Q.val(F,Q.mark(w)))
def low_reply(F):
    z,a,t=H.run_hybrid(E,ep,u,A,L,B,F)
    assert Q.qcheck(E,u,F,b'',z,ep)
    return z,a,t
# Fixed exact literal code; crucially no recompilation with each promotion.
F0=key((1,))
z0,a0,t0=low_reply(F0)
assert a0==(1,)
def source(i,h):
    if i in (0,2):return F0,(0,) # actual stable low YES even with invalid submission
    # Read entire actual low physical record, plus high opaque bit if present.
    z=h[0][3]
    assert z
    hsh=0
    for b in z:hsh=(hsh*3+b)%17
    w=P[hsh%2]
    if i==1:return key(w),tuple(1-x for x in w)
    if i==3:return key(w),w
    assert i==4
    v=P[1-hsh%2] if h[1][2]==0 else w
    return key(v),v
def abstract(port,sigma):
    hist=[];records=[];v=0
    for i in range(5):
        F,w=source(i,hist)
        if F==F0:
            z,a,t=low_reply(F)
            assert z==z0 and a==a0 and t==t0
            summary=(int(a is not None),a,None,z)
        else:
            a=next((x for x in port if valid(F,x)),None)
            summary=(int(a is not None),a,sigma[i],None)
        hist.append(summary)
        records.append((F,w,a))
        v=2*v+int(a is not None)
    return v,records
# Cache true low record to avoid re-running huge actual pack for every branch;
# separately verify exact duplicate physical replay below.
z2,a2,t2=low_reply(F0)
assert z2==z0 and a2==a0 and t2==t0
def low_reply(F):
    assert F==F0
    return z0,a0,t0
paths=list(product((0,1),repeat=5));port=[];promotions=checked=0
while True:
    old=[abstract(port,s) for s in paths]
    checked+=5*len(paths)
    bad=next(((i,F,w) for i,(_,rs) in enumerate(old) for F,w,a in rs
              if a is None and valid(F,w)),None)
    if bad is None:break
    j,F,w=bad
    assert w not in port;port.append(w);promotions+=1
    new=[abstract(port,s)[0] for s in paths]
    assert all(n>=o[0] for n,o in zip(new,old))
    assert new[j]>old[j][0]
assert set(port)==set(P)
# Actual native full Q replay on this same concrete code; high unique keys
# make relative ordering of repaired and compiled portfolios irrelevant.
hist=[];qbits=len(z0)+len(z2)
for i in range(5):
    F,w=source(i,hist)
    z,a,t=H.run_hybrid(E,ep,u,A,L,B,F)
    assert Q.qcheck(E,u,F,Q.mark(w),z,ep)
    if F==F0:
        assert z==z0
        hist.append((1,a,None,z))
    else:hist.append((int(a is not None),a,t%2,None))
    qbits+=len(z)
print('actual fixed native low full-Q / global repair controls',len(paths),'promotions',promotions,
      'abstract rounds',checked,'full actual packets',7,'bits',qbits)
# Low malformed/unsatisfiable via real separate branch; terminal decisions.
rawchecks=0
for C in ([],[[]],[[(0,0)]],[[(0,1)],[(0,0)]],[[(1,1)]],[[(0,0),(1,1)]],
          [[(0,1)],[(1,1)]]):
    F=H.enc(C)
    _,a,_=H.run_hybrid(E,ep,u,A,L,B,F,False)
    width=1+max((j for cl in C for j,b in cl),default=-1)
    exp=next((w for w in (A[:L] if width<=B else A[L:]) if valid(F,w)),None)
    assert a==exp;rawchecks+=1
print('physical low truth / high portfolio terminal controls',rawchecks)
