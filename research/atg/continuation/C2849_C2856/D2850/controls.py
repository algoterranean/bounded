from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify,constant_output,run_wrapper
words=list(product((0,1),repeat=2))
# Tiny index-circuit truth tables: each of the four unary Boolean functions
# is one literal or one constant. Evaluate before constructing actual output.
circs=[lambda i:0,lambda i:1,lambda i:i,lambda i:1-i]
fixtures=[encode_formula([[(0,bool(a)),],[(1,bool(b)),]]) for a,b in words]
fixtures.append(encode_formula([[(0,True)],[(0,False)],[(1,True)]]))
rep=fresh=0
for F in fixtures:
    C=next((tuple(fn(i) for i in range(2)) for fn in circs if raw_verify(F,tuple(fn(i) for i in range(2)))),None)
    sign,elapsed=run_wrapper(constant_output(C if C is not None else (0,0)),F,1)
    assert sign==any(raw_verify(F,w) for w in words)
    for w in words:
        assert (sign and C is not None and raw_verify(F,C)) or (not sign and not raw_verify(F,w))
        rep+=1
    for G in fixtures:
        if G==F:continue
        for w in words:
            b,t=run_wrapper(constant_output(w),G,1)
            assert b==raw_verify(G,w)
            fresh+=1
print(f'PASS {rep} repeated actual first-sign witness cases, {fresh} fresh actual five-tape wrapper decisions')
