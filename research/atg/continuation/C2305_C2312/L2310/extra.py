from descriptor import *
from itertools import product
A=((0,),(1,),(0,1))
E,ep,u=compile_desc(A)
# Actual code-only term accepts a parsed cache of the SAME serialized code,
# obtained in compile_desc by a checked independent N.parse.
F,w,k,t=code_escape(E,ep)
assert spec(A,F) is None and Q.val(F,Q.mark(w))
print('actual code-only escape', 'q',ep[0],'periods',len(A),'tested',k,'width',len(w),'clock steps',t)
# Raw formulas have varying forced widths. Each first occurrence is opposite to
# the forced bit, and a single length-one pattern is enough for all rows.
rows=[];words=[]
for n in range(1,9):
    w=(1,)*n;words.append(w)
    F=enc(tuple(((i,0),(i,1)) for i in range(n))+tuple(((i,1),) for i in range(n)))
    rows.append(F)
    assert spec((),F) is None and spec(((1,),),F)==w
    _,w1,t=run(E,ep,u,A,F,False);assert w1==w
V=[[int(Q.val(F,Q.mark(w))) for w in words] for F in rows]
assert V==[[int(i==j) for j in range(8)] for i in range(8)]
print('actual literal Val rank 8; descriptor incidence rank 1 (single period charge 4), native terminal comparison 8')
