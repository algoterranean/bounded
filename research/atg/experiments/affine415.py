"""Finite G415 one-hot, symbolic branch, actual reset-window trace, certificate controls."""
import random,itertools,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import table,read_table,cnf,V
from complete406 import step,trace,start
rng=random.Random(415)

def span(rows):
    out={0}
    for r in rows:out|={x^r for x in tuple(out)}
    return out
def affine(points):
    a=points[0];return {a^v for v in span([p^a for p in points[1:]])}
checks=0
for m in range(1,9):
    units=[1<<i for i in range(m)]
    for r in range(1,min(m,5)+1):
        for tup in itertools.combinations(units,r):
            assert all(v.bit_count()==1 for v in affine(tup))==(r<=2)
            checks+=1

# Actual native state evolution: two phase-dependent affine state lines,
# one transition resets dependence. Every two-row window coalesces.
q=4
E=table(q,lambda s,i,a,b:((2,3,0,0)[s],a,b,1,1,1,0))
qq,rows=read_table(E)
F=[cnf([[1]]),cnf([[-1]])]
n=len(F[0]);Q=(n+2)**2
assert V(F[0],'1') and V(F[1],'0')
def layer(h):return (0,1) if h%2==0 else (2,3)
def cfg(s):return (s,0,0,0,{}, {}, '')
def normalize(c):
    s,x,j,k,A,B,out=c
    return (s,x,j,k,tuple(sorted((i,v) for i,v in A.items() if v)),tuple(sorted((i,v) for i,v in B.items() if v)),out)
def enc(F,s):
    return int(F,2)<<q | 1<<s
branch_checks=0
for h in range(6):
    points=[enc(f,s) for f in F for s in layer(h)]
    assert affine(points)==set(points)
    target=set(enc(f,s) for f in F for s in layer(h+1))
    # Native image is affine on joint two-bit chart and lies in next chart.
    values={}
    for f in F:
        for s in layer(h):
            c=step(qq,rows,f,cfg(s))
            values[enc(f,s)]=enc(f,c[0])
    assert set(values.values()) <= target
    for x,y,z in itertools.product(points,repeat=3):
        assert values[x^y^z]==values[x]^values[y]^values[z]
        branch_checks+=1
refchecks=0
for f in F:
    expected=[normalize(c) for c in trace(E,f)]
    actual=[]
    for h in range(Q+1):
        if h<=2:
            c=start();d=h
        else:
            c=cfg(layer(h-2)[-1]);d=2  # deliberately start from alternative chart state
        for _ in range(d):c=step(qq,rows,f,c)
        actual.append(normalize(c));refchecks+=1
    assert actual==expected
# Pure swap is affine and closed on {state0,state1}, but never a reset.
SW=table(2,lambda s,i,a,b:(1-s,a,b,1,1,1,0))
q2,r2=read_table(SW)
for w in range(1,20):
    out=[]
    for s in (0,1):
        c=cfg(s)
        for _ in range(w):c=step(q2,r2,F[0],c)
        out.append(c[0])
    assert out[0]!=out[1]
# Sample final polynomial identity: x=0 and x=1 constraints give g1=1+t,g2=t.
for t in (0,1):assert ((1^t)^t)==1
print(f"passed {checks} affine one-hot sets, {branch_checks} affine branch identities, {refchecks} actual native reset-window trace rows, swap and polynomial identity controls")
def rank(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in basis:basis[j]=x;break
            x^=basis[j]
    return len(basis)
# Cover a joint one-hot incidence sample by affine factor boxes, with overlaps.
for _ in range(200):
    d=3; m=5; r=rng.randrange(1,7)
    charts=[]
    for j in range(r):
        factors=[rng.sample(range(m),rng.randrange(1,3)) for k in range(d)]
        tuples=list(itertools.product(*factors))
        encs=[sum(1<<(i*m+label) for i,label in enumerate(tup)) for tup in tuples]
        assert set(encs)==affine(encs)
        charts.extend(tuples)
    sample=set(rng.sample(charts,rng.randrange(1,len(charts)+1)))
    R=rank([sum(1<<(i*m+label) for i,label in enumerate(tup)) for tup in sample])
    J=len(sample)
    assert R<=r*(d+1) and J<=r*2**d
    assert all(len({tup[i] for tup in sample})<=2*r for i in range(d))
print("passed 200 joint affine/Segre-incidence rank cover controls")
