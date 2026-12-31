from rank_sat import *
from time import monotonic
raw=N.encode_formula([[(0,True)]])
_,D,_=S.build(raw,[0b111]);R=S.ST.compile_system(D.eqs)
mul=S.mulfield(0b11);a,ok=S.Q.evaluate(D,[1],0,mul);assert ok
w=R.witness(a,mul);assert R.check_witness(w,mul)
# Reverse actual rank-one basis extension, not knowledge of chosen source.
ext=S.ST.extract_solution(R,w,mul,lambda a:1)
v=tuple(ext[i]for i in range(D.n));assert v==(1,) and N.raw_verify(raw,v)
print('actual nonempty SAT->ST->SAT witness',len(raw),R.dim,R.k,'literal width',len(v),flush=True)
