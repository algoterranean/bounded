"""First-match local consistency with actual historical raw marked Val.
Finite descriptors/mock checker exercise the literal mask/roster/first-match
logic; no claim to universal enumeration or end-to-end native compilation."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N

def cnf(cs):return bytes(Q.mark(N.encode_formula(cs)))
def witness(x):return bytes(Q.mark(x))
def parse_sat(f,width):
    return next((witness(x) for x in product((0,1),repeat=width)
                 if Q.val(f,witness(x))),None)

F=cnf([[(0,True)]])
G=cnf([[(0,False)]])
H=cnf([[(0,True)],[(0,False)]])
E=cnf([[(0,True)],[(0,True)]])
W=[witness([0]),witness([1]),witness([0,0])]
assert Q.val(F,W[1]) and Q.val(G,W[0]) and not any(Q.val(H,w) for w in W)
assert Q.val(E,W[1])
# Only singleton negative residual used, which is exact historical word.
def R0(m,f,c):return f==H and c==b'\x01'
def R1(m,f,c):return R0(m,f,c) or len(c).bit_length()-1>=m
def checkpack(R,m,roster,rows,receipt):
    if [f for f,b,w in rows]!=roster:return False
    if any(b and not Q.val(f,w) for f,b,w in rows):return False
    neg=[f for f,b,w in rows if not b]
    return not neg or (len(neg)==1 and R(m,neg[0],receipt))
def hit(R,m,f,stages):
    for i,(roster,rows,c) in enumerate(stages):
        if checkpack(R,m,roster,rows,c):
            for x,b,w in rows:
                if f==x:return i,b,w
    return None

base=[([F],[(F,True,W[1])],b''),([G],[(G,True,W[0])],b''),
      ([H],[(H,False,b'')],b'\x01'),([E],[(E,True,W[1])],b'')]
# Exact first-hit coverage despite no accepted pack with whole target roster.
roster=[F,G,H,E]
for m in range(1,20):
    assert not any(L==roster and checkpack(R0,m,L,p,c) for L,p,c in base)
    assert all(hit(R0,m,f,base) is not None for f in roster)
# Deliberately unsafe ambient checker branch inaccessible to these prefixes
# at all large m. A long receipt genuinely accepts a satisfiable singleton.
count=conflict=0
for m in range(1,15):
    assert R1(m,F,b'\x00'*(1<<m)) and Q.val(F,W[1])
    for r in (R0,R1):
        for f in roster:
            z=hit(r,m,f,base)
            assert z and z[1]==any(Q.val(f,w) for w in W)
            for w in W:
                if not z[1]:
                    assert not Q.val(f,w);conflict+=1
            count+=1
    # Late bad positive formula marked NO. Local safety depends on first hit,
    # not every valid stage. Appending it never changes F's verdict.
    bad=([F],[(F,False,b'')],b'\x00'*(1<<m))
    assert checkpack(R1,m,*bad)
    assert hit(R1,m,F,base+[bad])==hit(R1,m,F,base)
    assert hit(R1,m,F,[bad]+base)[1] is False
print("Native first-match verdict checks",count,"negative literal Val conflicts excluded",conflict)
print("Global-safety violations and prefix-stability checks",14)
print("Whole-roster equality unavailable while finite prefix covers all rows",19)
