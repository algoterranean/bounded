from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def enc(x):
    return N.encode_formula([[(0,b),(0,not b)] for b in x]+[[(0,True)]])
def constant(sign,F):
    E=N.serialize([N.Row(1 if sign else 2,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
    p=N.parse(E,5);assert p
    q,rows=p;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[Q.snap(M)];M.step();h.append(Q.snap(M));assert M.s>=q
    return E,p,h
cnt=valid=rejects=0;raws=set()
for n in range(6):
    for x in product((False,True),repeat=n):
        F=enc(x);assert tuple(F) not in raws;raws.add(tuple(F))
        w=(1,);assert N.raw_verify(F,w);assert not N.raw_verify(F,(0,))
        # Constant sign fixtures, not a generic simulation of an EXP machine.
        for s in (False,True):
            E,p,h=constant(s,F);r=Q.build(E,F,h,2,w) if s else Q.build(E,F,h,2)
            ok=Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(w),r,p)
            assert ok==s
            valid+=int(ok);rejects+=int(not ok)
            if not s:assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark((0,)),r,p)
        cnt+=1
print('distinct satisfiable payload raws',cnt,'timely genuine YES passes',valid,'timely false NO rejects',rejects,'invalid dummy NO passes',cnt)
