import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify,constant_output,run_source
n=3
seeds=list(product((0,1),repeat=n))
# Irregular deterministic toy y=f(x)=(x0, x1 xor x2)
def f(x):return (x[0],x[1]^x[2])
def formula(y):
    # reject exactly nonpreimages; actual raw grammar with every variable in range.
    return encode_formula([[(i,not bool(a[i])) for i in range(n)] for a in seeds if f(a)!=y])
counts=0; bad=0
for x in seeds:
    y=f(x); F=formula(y)
    assert raw_verify(F,x)
    for w in seeds:
        assert raw_verify(F,w)==(f(w)==y)
        for accept in [False,True]:
            e=constant_output(w,accept)
            halted,out=run_source(e,F,2)
            solved=halted and raw_verify(F,out)
            if solved: assert f(out)==y
            else: bad+=1;assert raw_verify(F,x)
            counts+=1
print('actual native fixed-clock planted checks',counts,'witnessed failures',bad)
