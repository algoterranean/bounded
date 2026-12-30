"""Finite controls for the logical issued-signature condition.
This is not a signature implementation or empirical cryptographic security test.
"""
from itertools import product, combinations
# 4 raw keys: two actual SAT unit clauses, one actual ambient-SAT singleton
# hidden from this abstract selected witness store, one contradiction.
# Use exact tuple syntax, so separate raw keys can have same semantic sign.
keys=((('x',True),),(('x',False),),(('y',True),),(('z',True),('z',False)))
def val(f,a): return all(a.get(x,None)==bit for x,bit in f)
allassign=[dict(zip('xyz',bits)) for bits in product([False,True], repeat=3)]
ambient={i:any(val(k,a) for a in allassign) for i,k in enumerate(keys)}
assert ambient=={0:True,1:True,2:True,3:False}
represented={0:True,1:True,2:False,3:False}
# Issued-token control: if no fresh signatures accepted, verifier accepts only
# signed messages. Safety iff no intentionally signed positive; coverage iff
# all represented negatives signed. Finite enumeration only.
checks=safe=complete=0
for signed_bits in product([False,True],repeat=4):
    signed={i for i,b in enumerate(signed_bits) if b}
    for accepted_bits in product([False,True],repeat=4):
        accept={i for i,b in enumerate(accepted_bits) if b}
        if not accept<=signed: continue # no forgery premise
        safety=not any(represented[i] for i in accept)
        intended=not any(represented[i] for i in signed)
        if intended: assert safety;safe+=1
        if all(represented[i] or i in accept for i in range(4)):
            assert {2,3}<=signed; complete+=1
        checks+=1
# Partial signed hidden family has genuine ambient SAT keys, but no represented SAT:
signed={2}; accept=signed.copy()
assert all(ambient[i] and not represented[i] for i in signed)
assert not any(represented[i] for i in accept)
assert 3 not in accept # unsigned contradiction still missed
# Honest issuance on all keys wins coverage and loses safety even without forgery.
signed=set(range(4));accept=signed.copy()
assert all(represented[i] or i in accept for i in range(4))
assert any(represented[i] and i in accept for i in range(4))
# Polynomial paid cap for hypothetical length bounds (symbolic resource control).
# If sign length <=(p+F+2)^s and Eval output <=(p+F+z+2)^r,
# the fixed exponent D=r*(s+1)+r is ample for all base >=2.
cap=0
for p,F in product(range(1,17),range(0,16)):
    b=p+F+2
    for s,r in product(range(1,5),repeat=2):
        sig=b**s; history=(b+sig)**r; D=r*(s+1)+r
        assert sig+history<=b**D
        cap+=1
print(f'{checks} no-forgery table cases; {safe} safety rows; {complete} coverage rows; {cap} fixed polynomial cap checks')
