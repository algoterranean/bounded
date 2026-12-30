"""Actual historical marked source, guarded compressed chart and dead return."""
from pathlib import Path
import importlib.util,sys
from mass import *
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('z2083_codec',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
def signed(C):return tuple(tuple((abs(x)-1,int(x>0)) for x in cl) for cl in C)
def lit(C):return tuple(tuple((v+1) if b else -(v+1) for v,b in cl) for cl in C)
# Literal first raw key has disjoint raw argument blocks, not repeated clauses.
# Actual return circuit has shared source coordinates on these blocks.
m=96;n=33
signs=[int(((j*13+5)%17)<8) for j in range(m)]
F1=a.encode(tuple(tuple((4*i+j,signs[4*i+j]) for j in range(4)) for i in range(24)))
C1=a.parse(F1);cs=lit(C1)
good=[]
for g in range(3):
    for j in range(8):
        for v in (3*g,3*g+1,3*g+2,9+8*g+j):
            good.append((1<<v,1-signs[len(good)]))
# Actual second raw source clauses: candidate output positive on a literal
# iff projected input bit is 1. A genuine guarded raw proof projects clauses.
C2=tuple(tuple((v,1) for v in (3*g,3*g+1,3*g+2,9+8*g+j)) for g in range(3) for j in range(8))
B=[];proof=[]
for j,cl in enumerate(C2):
    if j<2:
        k=len(B);v=n+j
        B.extend((cl+((v,0),),cl+((v,1),)))
        proof.append((k,k+1,v,cl))
    else:B.append(cl)
sel=n+2
B.append(((sel,0),(sel,1)))
F2=a.encode(tuple(B));assert a.parse(F2)==tuple(B)
# Actual deterministic copy/complement and selector evaluator on raw second assignment.
# Dead branch maps the first two clauses respectively to t and ~t.
dead=list(good)
for j in range(8):dead[j]=(1,int(j>=4)^(1-signs[j]))
def evaluator(y):
    assert len(y)==sel+1
    u=sum(b<<i for i,b in enumerate(y[:n]))
    return output(good if y[sel] else dead,u)
# Plain all-coordinate affine chart fails mass test; restricted source image
# succeeds with a selected within-group forest and does not enumerate 2^33.
whole=[(1<<j,0) for j in range(m)]
qw=[eqs(c,whole) for c in cs];ew=forest(m,qw)
assert mass(m,qw,ew)>=1<<m
eg=[(8*g+j,8*g+j+1) for g in range(3) for j in range(7)]
qg=[eqs(c,good) for c in cs]
w,M,_=solve(n,cs,good,eg)
assert w is not None and a.verify(F1,a.mark(w))
assert mass(n,qg,[])>=1<<n and M<1<<n
# Derive actual raw source witness lifting for finite controls
r=Random(2083);passes=0
for k in range(120):
    root=tuple(1 if j<9 else r.randrange(2) for j in range(n))
    y=root+(r.randrange(2),r.randrange(2),1)
    assert a.verify(F2,a.mark(y))
    assert a.verify(F1,a.mark(evaluator(y)))
    y0=y[:-1]+(0,)
    assert a.verify(F2,a.mark(y0)) and not a.verify(F1,a.mark(evaluator(y0)))
    passes+=1
# Exact dead affine-copy preimage of actual first two clauses. Every coefficient
# has one root bit, so substitution and duplicate deletion are ordinary literal
# renaming, no hidden arithmetic SAT oracle. Both units have mixed truth.
pre=[]
for cl in C1[:2]:
    z=set()
    for i,b in cl:
        mask,c=dead[i]
        assert mask.bit_count()==1
        z.add((mask.bit_length()-1,b^c))
    pre.append(tuple(sorted(z)))
assert pre==[((0,1),),((0,0),)]
deadRaw=a.encode(tuple(pre));assert a.parse(deadRaw)==tuple(pre)
assert all(not a.verify(deadRaw,a.mark((b,))) for b in (0,1))
print('actual F1',len(F1),'bits, width',m,'actual F2',len(F2),'bits, width',a.width(a.parse(F2)))
print('actual source chart rank',n,'plain mass',mass(n,qg,[]),'forest mass',M,'capacity',1<<n,'whole-image rank',m)
print('actual marked positive lifts and opposite dead branches',passes,'pairs; exact preimage units',pre,'PASS')
