"""Finite controls for marker-terminated payload/first-terminal and sparse index renaming.
Not an EF compiler or textbook PV proof. The machine uses fixed finite-state
control with one proof-payload tape, for a two-unit-clause refutation fixture.
"""
from itertools import product

# F consists of two units, each signed: presence of opposite signs is UNSAT.
# z two bits selects their order (01 or 10); stop is a distinct transition.
# State (phase, tape, head, selected), fixed transitions in READ phases.
# The two-bit fixture proof verifies two distinct unit indices and opposing signs.
def nexts(F,s):
    phase,tape,head,sel=s
    if phase=='guess':
        return [(phase,tape+b,head,sel) for b in '01']+[('read0',tape,0,-1)]
    if phase=='read0':
        if len(tape)!=2: return [('reject',tape,head,sel)]
        return [('read1',tape,1,int(tape[0]))]
    if phase=='read1':
        i=int(tape[1]); ok=i!=sel and F[i]!=F[sel]
        return [('accept' if ok else 'reject',tape,2,sel)]
    return []

def build(F,z):
    h=[('guess','',0,-1)]
    for b in z: h.append(nexts(F,h[-1])[int(b)])
    h.append(nexts(F,h[-1])[-1])
    while nexts(F,h[-1]):h.append(nexts(F,h[-1])[0])
    return h

def exact(F,h):
    return bool(h) and h[0]==('guess','',0,-1) and h[-1][0]=='accept' and all(t in nexts(F,s) for s,t in zip(h,h[1:]))

def payload(h):
    return next(s[1] for s in h if s[0]=='read0')

accepted=records=edits=0
for F in product(range(2),repeat=2):
    anyacc=False
    for n in range(7):
        for zt in product('01',repeat=n):
            z=''.join(zt);h=build(F,z);records+=1
            ok=n==2 and z[0]!=z[1] and F[0]!=F[1]
            assert exact(F,h)==ok
            if ok:
                anyacc=True;accepted+=1
                assert payload(h)==z
                assert not exact(F,h+[h[-1]]) # terminal must be first
                for j,s in enumerate(h):
                    altered=h.copy();altered[j]=(s[0],s[1]+'0',s[2],s[3]);edits+=1
                    assert not exact(F,altered)
    assert anyacc == (F[0]!=F[1])

# Standard sparse variable indices, actual compact map and witness transports.
# Witness dictionaries carry only occurring vars, never an exponentially long array.
checks=0
indices=[1,2**127+1,2**255+19]
for signs in product([False,True],repeat=3):
    F=[[(indices[0],signs[0]),(indices[1],signs[1])],[(indices[2],signs[2])]]
    names=sorted({i for C in F for i,_ in C});t={i:j for j,i in enumerate(names)}
    G=[[(t[i],b) for i,b in C] for C in F]
    for bits in product([False,True],repeat=len(names)):
        x=dict(zip(names,bits)); y=dict(enumerate(bits))
        val=lambda C,a: all(any(a[i]==b for i,b in clause) for clause in C)
        assert val(F,x)==val(G,y);checks+=1

print(f'{records} exact fixture histories; {accepted} accepted; {edits} altered rows rejected; {checks} sparse-index witness transports')
