"""Finite explicit raw-pair tester. Does not test asymptotic hardness."""
from itertools import product
# Raw clauses over two variables, including empty and contradictory clauses.
lits=(-2,-1,1,2)
clauses=[()] + [(i,) for i in lits]+[(i,j) for i in lits for j in lits if i<j]
formulae=[()] + [(c,) for c in clauses] + [(c,d) for c in clauses for d in clauses]
ws=list(product((False,True),repeat=2))
def val(f,w):
    return all(any(w[abs(i)-1]==(i>0) for i in c) for c in f)
def native(e,f,cap):
    # bounded actual running steps, proper witness output if programmed
    if e==0:return (False,None,1)
    if e==1:return (True,(False,False),1)
    if e==2:
        for t,w in enumerate(ws,1):
            if t>cap:return (None,None,t)
            if val(f,w):return (True,w,t)
        return (False,None,len(ws))
    if e==3:return (None,None,cap+1)
def Q(e,f,w,cap):
    out,v,t=native(e,f,cap)
    return t<=cap and out is not None and (val(f,v) if out else not val(f,w))
def tester(e,cap,fuel):
    consumed=0
    for f in formulae:
        for w in ws:
            if consumed>=fuel:return ('insufficient',None)
            consumed+=1
            if not Q(e,f,w,cap):return ('fail',(f,w))
    return ('all-good',None)
count=0
for e in range(4):
    for cap in range(1,7):
        fails=[(f,w) for f in formulae for w in ws if not Q(e,f,w,cap)]
        r,p=tester(e,cap,len(formulae)*len(ws))
        assert (r=='fail')==bool(fails)
        if p:assert not Q(e,*p,cap)
        r0,p0=tester(e,cap,0)
        assert r0=='insufficient' and p0 is None
        count+=len(formulae)*len(ws)
assert tester(2,4,len(formulae)*len(ws))[0]=='all-good'
print(dict(actual_raw_pair_checks=count,fully_paid_tests=24,unpaid_tests=24))
