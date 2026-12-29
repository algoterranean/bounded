"""Exact per-list fair bets and actual marked-CNF list witness controls."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import sys,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def mark(w):return bytes(Q.mark(w))
def cap(prefix,specified,initial):
    x=initial
    for i,b in enumerate(prefix):
        if i in specified:x*=2 if b else 0
    return x
checks=0
rng=random.Random(2341)
for m in (2,3,4,5):
    for _ in range(30):
        S=set(rng.sample(range(1<<m),rng.randrange(1,1<<m)))
        initial=F(1,2**(2*m+4))
        prefix=tuple(rng.randrange(2) for _ in range(rng.randrange(1<<m)))
        assert cap(prefix,S,initial)==(cap(prefix+(0,),S,initial)+cap(prefix+(1,),S,initial))/2
        # All actual specified list bits positive means a capital multiplier.
        good=tuple(int(i in S) for i in range(1<<m))
        assert cap(good,S,initial)==initial*2**len(S)
        checks+=1
for m in range(1,11):
    # advice accounts at most sum_{l<=m}2^l; normalized program and length.
    weights=sum((F((1<<(m+1))-1,2**(2*m+2+i)) for i in range(1,m+1)),F(0))
    assert weights<=F(1,2**(m+1))
    if 4*m<=2**m:
        assert F(1,2**(2*m+2+1))*2**(4*m)==2**(2*m-3)
print('fair list betting / exact coding cost cases',checks)
# Actual raw CNF: list k distinct m-bit words all first bit 1, with a
# genuine XOR auxiliary per pair/coordinate. This finite easy verifier
# calibrates the literal Cook-style projection, not the measure-hard L.
m=3;k=3;C=[];nextVar=m*k
for i in range(k):C.append(((i*m,1),))
aux=[]
for i,j in combinations(range(k),2):
    group=[]
    for b in range(m):
        x=i*m+b;y=j*m+b;z=nextVar;nextVar+=1;group.append(z);aux.append((x,y,z))
        # actual 3CNF truth-table clauses for z=x XOR y
        for a,b,c in product((0,1),repeat=3):
            if c!=(a^b):C.append(((x,1-a),(y,1-b),(z,1-c)))
    C.append(tuple((z,1) for z in group))
raw=mark(N.encode_formula(C))
def lift(words):
    w=[bit for word in words for bit in word]+[0]*len(aux)
    for x,y,z in aux:w[z]=w[x]^w[y]
    return tuple(w)
projchecks=0
for words in product(tuple(product((0,1),repeat=m)),repeat=k):
    w=lift(words);ok=all(x[0] for x in words) and len(set(words))==k
    assert bool(Q.val(raw,mark(w)))==ok
    if ok:
        assert tuple(tuple(w[i*m:i*m+m]) for i in range(k))==words
    projchecks+=1
W=lift(((1,0,0),(1,0,1),(1,1,0)))
assert Q.val(raw,mark(W))
invalid=list(W);invalid[0]=0
assert not Q.val(raw,mark(invalid))
clock=mark((1,))
qbits=0
for terminal in (1,2):
    E=N.serialize([N.Row(terminal,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
    ep=N.parse(E,5);M=N.Machine(Q.unmark(raw),5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=Q.packet(P.build(E,Q.unmark(raw),hist,1,W if terminal==1 else None))
    assert Q.qcheck(E,clock,raw,mark(invalid),z,ep)
    assert Q.qcheck(E,clock,raw,mark(W),z,ep)==(terminal==1)
    qbits+=len(z)
print('actual list Cook-style Val projection controls',projchecks,'real full Q packets',2,'bits',qbits)
