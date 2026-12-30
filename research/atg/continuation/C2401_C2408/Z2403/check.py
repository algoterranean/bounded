from vl import *
from itertools import product
counts=[0,0,0]
for a in range(5):
    for successors in product(range(-1,a),repeat=a):
        E={(x,y) for x,y in enumerate(successors) if y>=0}
        Y=conn(a,E);assert out(a,E) and check_conn(a,E,Y)
        assert Y==single_to_conn(a,E);counts[0]+=1
        if -1 not in successors:
            assert single(a,E)==conn_to_single(a,E);counts[1]+=1
for E in ({(0,0),(0,1)},{(1,0),(1,1)}):
    assert not out(2,E);counts[2]+=1
print('actual functional-partial UniCONN controls',counts[0],'SinglePATH conversions',counts[1],'invalid guard',counts[2])
E,ep=native_code();q=ep[0];count=0;bits=0;prefix=0;cnfbits=0;rejected=0;tries=0
for n in range(4):
    for x in product((0,1),repeat=n):
        rows=history(ep,x);T=len(rows)-1;yes=rows[-1][1]==q
        assert yes==(sum(x)%2==0)
        Z=P.pack(E,x,rows);assert P.check_trace(E,Q.mark(x),T,Z,yes,ep)
        assert P.check_clock(n,T,1,P.pack_clock(n,T,1))
        bits+=len(Z);count+=1
        for v in range(T+1):
            F=prefix_cnf(x,v,ep);w=prefix_lift(rows[:v+1],q,n)
            assert Q.val(F,w)
            assert prefix_project(F,w,q,n)==rows[:v+1]
            bad=Q.unmark(w);bad[0]^=1
            assert not Q.val(F,Q.mark(bad));rejected+=1
            prefix+=1;cnfbits+=len(Q.unmark(F))
        # Polynomial appointment enumeration: toy candidates know parity trace,
        # but only supply genuine full trace when guessed t=T and p=verdict.
        # Read unique ambient verdict from genuine checked trace, no trusted selector.
        found=None
        for t,p in product(range(n+3),range(n+3)):
            cand=rows if t==T and p==int(yes) else rows[:-1]
            tries+=1
            if first_terminal(ep,x,t,cand):
                assert t==T
                got=cand[-1][1]==q
                assert got==yes
                found=got
        assert found==yes
print('actual native complete traces',count,'packed bits',bits,'prefix historical raw Val/projections',prefix,'raw bits',cnfbits,'corrupt rejects',rejected,'appointment candidate checks',tries)
