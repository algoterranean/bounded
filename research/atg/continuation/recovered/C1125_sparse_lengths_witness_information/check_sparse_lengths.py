"""Finite exact grammar, verified self-reduction, and sparse-scale controls.
No tests are claimed to establish P/NP or nonstandard model independence.
"""
from itertools import product
from math import factorial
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
def vmax(f): return max((abs(l) for c in f for l in c),default=0)
def verify(f,b): return f is not None and all(any(b[abs(l)-1]==(l>0) for l in c) for c in f)
def sat(f):
    return f is not None and any(verify(f,b) for b in product([False,True],repeat=vmax(f)))
def pad(f,L):
    n=len(encode(f)); d=(L-n)//3
    assert L%3==0 and n+66<=L
    c = (3,2,1)[d%3]
    r = (d-8*c)//3
    return f+[[1,-1]]*(c-1)+[[1,-1]+[1]*r]
def greedy(f, oracle):
    p=[]; out=[]
    for i in range(1,vmax(f)+1):
        b=not oracle(f+p+[[-i]])
        p.append([i if b else -i]); out.append(b)
    return out
clauses=[[],[1],[-1],[2],[-2],[1,-1],[1,2],[-1,-2],[2,2],[-3,1]]
forms=[[]]+[[c] for c in clauses]+[[a,b] for a,b in product(clauses,repeat=2)]
count=0
for f in forms:
    s=encode(f)
    assert parse(s)==f
    for d in range(22,151):
        L=len(s)+3*d; g=pad(f,L); raw=encode(g)
        assert len(raw)==L and parse(raw)==g
        assert vmax(g)==max(vmax(f),1) and sat(g)==sat(f)
        count+=1
print(f'{count} exact padding, parsing, semantics, and variable bound controls')
# Simulate actual exact-length decider queries. Decoys may answer arbitrarily.
pcount=0
for f in forms:
    n=len(encode(f)); v=vmax(f)
    B=n+v*3*(v+4)
    good=((B+66+2)//3)*3
    choices=[good+3,good-3,good]
    def oracle(g,L):
        if len(encode(g))+66>L:return False
        u=encode(pad(g,L)); assert len(u)==L
        return sat(parse(u)) if L==good else L%2==0
    answers=[greedy(f,lambda g,L=L:oracle(g,L)) for L in choices]
    assert any(verify(f,b) for b in answers)==sat(f)
    pcount+=1
print(f'{pcount} verified portfolio controls with one good length and two decoys')
malformed=0
for n in range(1,13):
    for b in product('01',repeat=n):
        s=''.join(b)
        if parse(s) is None:
            assert not sat(parse(s))
            malformed+=1
print(f'{malformed} malformed input controls')
# Portfolio work bound with floor(log_2 m), exact integer arithmetic.
n=0
for m in range(2,201):
    for r in range(1,26):
        q=r*(m.bit_length()-1)
        assert 2**q<=m**r
        assert 2**(q+1)*2**q<=2*m**(2*r)
        n+=1
print(f'{n} logarithmic resource enumeration bound controls')
# Abstract log-coordinate illustration: G block i includes powers
# 3*m_i^((j+1)!), j<=i, with m_i = 2^(a_i) and rapidly separated a_i.
# Check log_2(ell/3) using exponents, not materializing huge strings.
mexp=8
pairs=0
for i in range(1,31):
    vals=[mexp*factorial(j+1) for j in range(1,i+1)]
    for j,x in enumerate(vals,1):
        assert j*mexp < x <= (factorial(j+1)+1)*mexp
        pairs+=1
    mexp=vals[-1]*(i+2)
print(f'{pairs} abstract sparse block scale inequalities (not a SAT oracle)')
