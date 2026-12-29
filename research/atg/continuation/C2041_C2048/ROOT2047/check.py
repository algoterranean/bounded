from pathlib import Path
import importlib.util,sys,itertools
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
# Tiny actual raw database, truthful canonical witness externally found by exact
# enumeration (finite diagnostic analogue of SAT oracle prefix extraction).
F=[raw.encode(C) for C in ([((0,1),)], [((0,0),)], [((0,1),),((0,0),)], [((0,1),(1,1))], [()], [((0,0),(1,1))])]
def witness(f):
 m=raw.width(raw.parse(f))
 return next((raw.mark(v) for v in itertools.product((0,1),repeat=m) if raw.verify(f,raw.mark(v))),None)
V=[witness(f) for f in F]
assert V[0] and V[1] and V[2] is None and V[3] and V[4] is None and V[5]
checks=good=mask=repeat=0
# Ideal h outputs independent of public seed bytes; predicate chooses actual
# raw with dependence on both public seeds and actual full previous witness.
for a,b,x,y in itertools.product(range(4),range(4),(0,1),(0,1)):
 i=(a+3*b)%len(F);f=F[i]
 w=V[i];g1=(bool(w)==bool(x))
 if not g1:checks+=1;continue
 # Include entire canonical witness bytes, public seed and sign in arbitrary
 # deterministic second key selection; choose duplicates on some inputs.
 j=(i+b+a+x+sum(w or ()))%len(F)
 if a%3==0:j=i
 g=F[j];verdict=x if g==f else y
 g2=bool(V[j])==bool(verdict)
 repeat+=g==f;mask+=g!=f;good+=g2;checks+=1
assert good*4>=checks
print('actual raw two-round ideal-sign controls',checks,'all good',good,'good repeats',repeat,'fresh second masks',mask)
# Finite integer additive-error recurrence and stage-scale slack checks.
from fractions import Fraction
for a in range(4,12):
 eta=Fraction(1,2**a)
 assert Fraction(1,4)-eta/2-eta>0
print('positive survival error levels',8)
