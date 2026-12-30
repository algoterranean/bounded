from random import Random
from itertools import product
from pathlib import Path
import importlib.util,sys
r=Random(1733)
count=0
# Full-cut aligned exponent arithmetic, explicitly check all integer bounds.
for _ in range(4000):
    m=r.randrange(3,40);s=r.randrange(1,8);t=r.randrange(1,8);E=r.randrange(1,8)
    n=r.randrange(m,m**t+1)
    J=(E+2)*(s+1)*(t+1)
    H=(E+1)*s+1
    b=(n+2)**(E+1)
    assert n>=m and n<=m**t
    assert n+2<=m**(t+1)
    assert b**s<=m**J
    assert b**s<=(n+2)**H
    assert (n+2)**E<=b
    count+=1
# A finite actual old raw fixture: q accepts exact listed keys with genuine one-bit
# records; Bad checks existence of a SAT key in that list within explicit length L.
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys1733',p)
K=importlib.util.module_from_spec(sp);sys.modules[sp.name]=K;sp.loader.exec_module(K)
def wit(F):
    return [K.mark(w) for w in product((0,1),repeat=K.width(K.parse(F))) if K.verify(F,K.mark(w))]
def bad(q,L):
    fs=[F for F in q if len(F)<=L]
    if not fs:return K.encode(((),)),fs,0
    n=max(K.width(K.parse(F)) for F in fs)
    C=[tuple((n+j,True) for j in range(len(fs)))]
    for j,F in enumerate(fs):
        C.extend(cl+((n+j,False),) for cl in K.parse(F))
    return K.encode(tuple(C)),fs,n
fs=[K.encode(cs)for cs in ((),((),),(((0,True),),),(((0,False),),),(((0,True),),((0,False),)),(((0,True),(0,False)),))]
for _ in range(12):
    fs.append(K.encode(tuple(tuple((r.randrange(2),bool(r.randrange(2))) for _ in range(r.randrange(3))) for _ in range(r.randrange(3)))))
W={F:wit(F) for F in fs}
guards=lifts=0
for _ in range(350):
    q=r.sample(fs,r.randrange(1,5));L=r.randrange(1,max(map(len,fs))+2)
    B,inc,n=bad(q,L);wb=wit(B)
    assert bool(wb)==any(W[F] for F in inc)
    for j,F in enumerate(inc):
        for a in W[F]:
            bits=list(K.unmark(a))
            z=K.mark(tuple(bits+[0]*(n-len(bits))+[int(k==j) for k in range(len(inc))]))
            assert K.verify(B,z);lifts+=1
    if not wb: # A proof used by a globally sound guard system can only attest this case.
        assert not any(W[F] for F in inc)
    guards+=1
# Explicit state graph for signature disclosure ordering: Q is SAT iff H signed.
# H itself is fixed UNSAT. No forgery simulation.
bad_orders=good_orders=0
for seq in ((0,1),(1,0),(0,),(1,),()):
    signed=set();sound=True
    for j in seq:
        signed.add(j)
        if 0 in signed and 1 in signed:sound=False
    # index 0=Q, index1=H; signing H supplies Q witness.
    if sound:good_orders+=1
    else:bad_orders+=1
assert bad_orders==2
print('aligned exponent arithmetic controls',count,'raw guard polarity controls',guards,'actual raw witness lifts',lifts,'signature capability schedules',good_orders+bad_orders)
