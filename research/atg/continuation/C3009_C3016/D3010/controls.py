"""Native constant-sign hardwired-code family: actual first-terminal
packets, same-status queries, then required opposite-status failure.
Tiny status fixture, not implementation of EXP-complete L."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
S=[N.encode_formula([[(0,True)]]),
   N.encode_formula([[(0,False),(0,True)],[(0,True)]]),
   N.encode_formula([[(0,True),(0,False)]])]
U=[N.encode_formula([[(0,True)],[(0,False)]]),
   N.encode_formula([[(0,False),(0,True)],[(0,False)],[(0,True)]])]
ws=[(),(0,),(1,)]
def sat(F):return any(N.raw_verify(F,w) for w in ws)
assert all(map(sat,S)) and all(not sat(F) for F in U)
def code(sign):
    return N.serialize([N.Row(1 if sign else 2,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
def assess(E,sign,F,w):
    p=N.parse(E,5);assert p
    q,tab=p;M=N.Machine(F,5,q,lambda st,a,v:tab[N.scan_index(st,a,v)])
    h=[Q.snap(M)];M.step();h.append(Q.snap(M));assert M.s>=q
    a=next((a for a in ws if N.raw_verify(F,a)),(0,))
    r=Q.build(E,F,h,1,a) if sign else Q.build(E,F,h,1)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(w),r,p)
    assert ok==(sat(F) if sign else not N.raw_verify(F,w))
    return ok
cnt=good=bad=switch=0
for sign in (False,True):
    E=code(sign)
    matching=S if sign else U
    opposite=U if sign else S
    for a,b in product(matching,repeat=2):
        for w,v in product(ws,repeat=2):
            # First two may be different raw formulas but same status.
            assert assess(E,sign,a,w) and assess(E,sign,b,v)
            cnt+=2;good+=2
        # Two actual passing prefix calls, then chosen opposite-status
        # formula suffices for failed record (NO needs genuine witness).
        for f in opposite:
            w=(1,) if not sign else ()
            assert not assess(E,sign,f,w)
            cnt+=1;bad+=1;switch+=1
    # Check every submitted challenge, not just witness used in proof.
    for f in S+U:
        for w in ws:
            ok=assess(E,sign,f,w);cnt+=1;good+=int(ok);bad+=int(not ok)
print('native Q checks',cnt,'passing',good,'failing',bad,'matching-status prefixes with real switched failure',switch)
