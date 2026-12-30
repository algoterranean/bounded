"""Finite controls for C1121. Not a test of the independence theorem."""
from itertools import product
from math import ceil

OPEN,CLOSE,POS,NEG,NAME,END=('000','001','010','011','100','101')
def encode(f):
    return ''.join(OPEN+''.join((POS if l>0 else NEG)+NAME*abs(l)+END for l in c)+CLOSE for c in f)
def parse(s):
    if len(s)%3 or set(s)-{'0','1'}: return None
    ts=[s[i:i+3] for i in range(0,len(s),3)]
    at=0; out=[]
    while at<len(ts):
        if ts[at]!=OPEN: return None
        at+=1; c=[]
        while at<len(ts) and ts[at]!=CLOSE:
            sign=ts[at]; at+=1
            if sign not in (POS,NEG): return None
            n=0
            while at<len(ts) and ts[at]==NAME: at+=1; n+=1
            if not n or at==len(ts) or ts[at]!=END: return None
            at+=1; c.append(n if sign==POS else -n)
        if at==len(ts): return None
        at+=1; out.append(c)
    return out
def sat(f):
    if f is None: return False
    n=max((abs(l) for c in f for l in c),default=0)
    return any(all(any(b[abs(l)-1]==(l>0) for l in c) for c in f)
               for b in product([False,True],repeat=n))
taut=encode([[1,-1]])
assert taut=='000010100101011100101001'
def pad(s,m):
    return s+taut*((max(0,m-len(s))+23)//24)
clauses=[[],[1],[-1],[2],[-2],[1,-1],[1,2],[-1,-2]]
forms=[[]]+[[c] for c in clauses]+[[a,b] for a,b in product(clauses,repeat=2)]
nchecks=0
for f in forms:
    s=encode(f)
    assert parse(s)==f
    for m in range(1,251):
        t=pad(s,m)
        assert max(m,len(s))<=len(t)<max(m,len(s))+24
        assert sat(parse(t))==sat(f)
        nchecks+=1
print(f"{nchecks} exact grammar/length/truth padding controls, including empty conjunction and empty clauses")
malformed=0
for n in range(1,13):
    for b in product('01',repeat=n):
        s=''.join(b)
        if parse(s) is None:
            # Wrapper rejects before padding; unmarked set is separately guard-vacuous.
            assert not sat(parse(s))
            malformed+=1
print(f"{malformed} malformed raw words through length 12 reject at validation")
clocks=0
for m in range(1,61):
    for r in range(0,m+1):
        t=m**r
        for n in (0,1,m,m*m):
            assert t<=(n+2)**(m*m)
            clocks+=1
print(f"{clocks} exact ordinary-clock controls for d=m²")
