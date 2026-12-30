"""Actual historical raw queries and physical receipts for a finite
Boolean-oracle decision tree. The oracle may adapt to receipt bits."""
from pathlib import Path
from itertools import product
P=Path(__file__).resolve().parents[2]/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(P)}
exec(P.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
ctx['code'],ctx['parsed']=ctx['literal_code']((0,0))
P=N.encode_formula([[(0,True),(0,False)]])
M=N.encode_formula([[(0,False),(0,True)]])
# Both literal formulae SAT; sign reader returns YES/NO respectively.
assert tuple(P)!=tuple(M)
def first(bits):
    a,b=bits
    return (P,(b,)) if a else (M,())
def second(q,z,bits,attack=False):
    a,b=bits
    # Query depends on actual previous proof data: YES witness here
    # is one concrete bit; NO receipt has no assignment.
    payload=tuple(Q.unmark(z.assignment)) if z.yes else ()
    assert len(payload)<=1
    if attack and payload==(1,) and a and b:return (M,(1,))
    return (P,(a^b^sum(payload),)) if b else (M,())
def key(q):return tuple(q[0]),tuple(q[1])
def reply(q,choice,memo):
    k=key(q)
    if k not in memo:memo[k]=packet(q[0],(choice,)) if tuple(q[0])==tuple(P) else packet(q[0])
    return memo[k]
leaf=checks=rejects=paths=0
for selector,attack in product((0,1),repeat=2):
    memo={}
    for a in product((0,1),repeat=2):
        q=first(a);z=reply(q,selector,memo)
        assert legal(q[0],z,q[1]);checks+=1
        for b in product((0,1),repeat=2):
            q1=second(q,z,b,attack);z1=reply(q1,selector,memo)
            ok=legal(q1[0],z1,q1[1])
            assert ok == (not(attack and z.yes and selector==1 and b==(1,1)))
            leaf+=1
            if ok:checks+=1
            else:rejects+=1
            # Exact oracle continuation depends on actual previous z.
            if a==(selector,1-selector) and b==(int(z.yes),selector):
                paths+=1;assert key(q1) in memo
    # Complete-pair memo separates valid/invalid assignments at same raw M.
    if attack and selector:assert (tuple(M),(1,)) in memo
print('two-round explicit leaves',leaf,'actual Q passes',checks,'real failed raw challenge branches',rejects,'real selected oracle paths',paths)
# Verify canonical sorted factorization relation on small standard N:
# finite candidate menu extraction has unique valid result.
def isprime(n):return n>=2 and all(n%k for k in range(2,n))
def mul(xs):
    z=1
    for x in xs:z*=x
    return z
def fac(n):
    out=[]
    for p in range(2,n+1):
        while n%p==0 and n>1:out.append(p);n//=p
    return tuple(out)
def valid(n,fs):
    return tuple(sorted(fs))==fs and all(isprime(v) for v in fs) and mul(fs)==n
Ncases=0
for n in range(2,100):
    actual=fac(n)
    menu=[(),(n,),actual[::-1],actual,(1,)+actual,actual+(2,)]
    valid_set={x for x in menu if valid(n,x)}
    assert valid_set=={actual}
    Ncases+=1
print('canonical factorization finite menu checks',Ncases)
