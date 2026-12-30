"""Full affine hash evaluation, exact historical total NAND image density,
independent augmented-point fiber counts, and restricted-trace scales."""
from pathlib import Path
import sys,itertools,collections
from fractions import Fraction
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
from compiler import physical

# Tiny actual fixed-width historical NAND map (arbitrary malformed fields
# included): two input variables, one gate, four output truth bits.
N,G,M=2,1,4;w=(N+G).bit_length()
image={}
for c in range(1<<(2*w*G)):
    y=sum(physical(N,G,c,j)<<j for j in range(M));image[y]=c
rho=Fraction(len(image),1<<M)
# Full affine hash from two data bits to four output bits, 12 random bits.
# Augmented points (0,1,2) in numeric form before appended offset column
# are affinely independent; fourth (3) dependent.
D=2;rowsWidth=D+1;mask=(1<<rowsWidth)-1
points=[0,1,2];dependent=[0,1,2,3]
def ev(r,x):
    xp=x|(1<<D);return sum((((r>>(rowsWidth*i))&mask & xp).bit_count()&1)<<i for i in range(M))
def dag_eval(r):
    d=DAG(D);z,o=d.consts();outs=[]
    for i in range(M):
        vec=(r>>(rowsWidth*i))&mask;v=o if vec>>D&1 else z
        for j in range(D):
            if vec>>j&1:v=d.xor(v,j)
        outs.append(v)
    return d,outs
hist=collections.Counter();hist_dep=collections.Counter();good=0;dep_good=0;actual=0;compiler_checks=0
for r in range(1<<(rowsWidth*M)):
    y=tuple(ev(r,x) for x in points);yd=tuple(ev(r,x) for x in dependent)
    hist[y]+=1;hist_dep[yd]+=1
    if all(v in image for v in y):good+=1
    if all(v in image for v in yd):
        dep_good+=1
        # For tiny good seed, exact compiler output for every actual domain point
        # obtained from exhaustively known old code preimages (finite only).
        for v in yd:
            c=image[v]
            assert sum(physical(N,G,c,j)<<j for j in range(M))==v;compiler_checks+=1
    d,outs=dag_eval(r)
    for x in dependent:
        wires=[x>>i&1 for i in range(D)]
        for a,b in d.rows:wires.append(1-wires[a]*wires[b])
        assert sum(wires[o]<<i for i,o in enumerate(outs))==ev(r,x);actual+=M
assert len(hist)==(1<<M)**3 and set(hist.values())=={1}
assert Fraction(good,1<<(rowsWidth*M))==rho**3
assert len(hist_dep)==(1<<M)**3 and len(hist_dep)<(1<<M)**4
print('actual TT image',len(image),'of',1<<M,'uniform density',rho,'independent triples',len(hist),'dependent 4-tuples',len(hist_dep),'good seed fraction',Fraction(good,1<<(rowsWidth*M)),'all-domain good seeds',dep_good,'compiler fixture checks',compiler_checks,'native affine NAND output checks',actual)
# Fixed-x offset enumeration: each target occurs exactly once at each matrix.
for A in range(1<<(D*M)):
    rbase=0
    for i in range(M):rbase|=((A>>(D*i))&((1<<D)-1))<<(rowsWidth*i)
    for x in dependent:
        ys=[]
        for b in range(1<<M):
            r=rbase|sum(((b>>i)&1)<<(rowsWidth*i+D) for i in range(M));ys.append(ev(r,x))
        assert sorted(ys)==list(range(1<<M))
print('fixed point uniform offset fiber checks',1<<(D*M+2))
count=0
for a in range(5):
  for m in range(1,25):
    for q in range(1,9):
      delta=Fraction(1,1<<(a*m));eps=Fraction(1,1<<(a*m+q*(m+6)))
      for j in range(q):
        tau=Fraction(1,1<<(a*m+j*(m+6)));ideal=tau/(1<<m)
        assert eps<=ideal/64 and ideal-eps>=ideal/2
        assert ideal/8>=Fraction(1,1<<(a*m+(j+1)*(m+6)))
        count+=1
print('exact restricted RWZ trace density slack checks',count)
