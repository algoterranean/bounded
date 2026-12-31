"""Exact economical comparator and genuine old physical clock packets."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def short(b,t,d):
    x=1
    for _ in range(min(d,t.bit_length())):x=min(t,b*x)
    return x
small=checked=bad=0
for n,t,d in product(range(0,8),range(1,29),range(1,10)):
    c=short(n+2,t,d)
    assert c==min(t,(n+2)**d);small+=1
    if c==t:
        W=Q.pack_clock(n,t,d)
        assert Q.check_clock(n,t,d,W)
        assert len(W)==(d+1)*(t+1)+1 and d<len(W) and t<len(W)
        # corrupt last row: remove its unique hot bit, no reinterpretation.
        C=W[:];C[d*(t+1)+t]=0
        assert not Q.check_clock(n,t,d,C);bad+=1
        checked+=1
large=0
for b,t,e in product((2,3,257),(1,2,5,17,65537),(128,256,500,1024)):
    d=(1<<e)+13
    assert short(b,t,d)==t;large+=1
    # deliberately no paid rectangle at astronomical d.
# Exact historical full Q signs on genuine constant-return native machines.
qcount=0
for C in [[[(0,1)]],[[(0,0)]]]:
    F=N.encode_formula(C)
    for sign in (1,2):
        E=N.serialize([N.Row(sign,(0,)*5+(1,)+(1,)*5)for _ in range(4*3**5)],1,5)
        parsed=N.parse(E,5); q,rows=parsed
        M=N.Machine(F,5,q,lambda st,a,w:rows[N.scan_index(st,a,w)])
        h=[Q.snap(M)];M.step();h.append(Q.snap(M))
        for d in (1,2,4):
            assignment=(C[0][0][1],) if sign==1 else ()
            # NO uses deliberately invalid challenge on this small SAT raw;
            # Q local negative reply is challenge-safe, not global UNSAT.
            rec=Q.build(E,F,h,d,assignment)
            challenge=Q.mark(()) if sign==2 else Q.mark((1,))
            assert Q.check_q(E,Q.mark(F),Q.mark((1,)*d),challenge,rec,parsed)
            assert short(len(F)+2,rec.t,d)==rec.t
            qcount+=1
print("short comparator exact comparisons",small,"accepted paid clocks",checked,"tampered rejected",bad,
      "huge binary degree controls",large,"actual Q checks",qcount)
