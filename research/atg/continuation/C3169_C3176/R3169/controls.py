from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
sys.path.insert(0,str(R/'C3161_C3168/R3161'))
import outer as O
from hidden_witness import code,extract
N=O.N; P=O.P
E,rows,q=code(N);ep=(q,rows)
dummy=(bytearray(),bytearray()); empty=bytearray()
def ctl(F,d):
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:
        M.step();H.append(P.snap(M))
    n=1+max(i for C in F_cs for i,_ in C)
    c=P.build(E,F,H,d,None);z=O.packet(c)
    a=extract(P,c,n)
    assert N.raw_verify(F,a)
    return z,O.mark(a),c.t
def checks(u,qs,zs):
    return [O.qcheck(E,u,F,w,z,ep) for (F,w),z in zip(qs,zs)]
def stage(u,prior,nominal):
    # Same latch on actual Q over the recomputed selected query,
    # not stale nominal query or just simulated sign.
    return nominal if all(prior) else dummy
native=0
for F_cs in ([[(0,True)]], [[(0,False)]], [[(0,True),(1,False)]], [[(0,True)],[(1,True)]]):
    F=tuple(N.encode_formula(F_cs));d=20;u=O.mark([1]*d);fm=O.mark(F)
    z,a,t=ctl(F,d)
    # Prefix1 is genuinely invalid in first case; prefix2 genuinely
    # invalid in second; suffix slots always actual guard once false.
    for fail in (0,1):
        prior=[]
        qs=[]
        zs=[z,z,empty,empty]
        raw=[(fm,a if fail==0 else O.mark(())),(fm,a),(fm,a),(fm,a)]
        for i in range(4):
            query=stage(u,prior,raw[i]);qs.append(query)
            prior.append(O.qcheck(E,u,*query,zs[i],ep))
        assert prior==[j!=fail for j in range(4)]
        assert checks(u,qs,zs)==prior
        native+=2*len(qs)
        print('literal critical prefix',fail+1,'raw',len(F),'elapsed',t,'outer bits',len(z))
    # Critical old suffix stage on disabled prefix: these are finite
    # demonstrations, not an actual extracted universal suffix W.
    for fail in (2,3):
        qs=[dummy if i!=fail else (fm,a) for i in range(4)]
        zs=[empty if i!=fail else z for i in range(4)]
        assert checks(u,qs,zs)==[i!=fail for i in range(4)]
        native+=4
    # Guard must accept arbitrary numeric canonical record, including
    # a real complete z and empty; but never waive legality.
    assert O.qcheck(E,u,*dummy,z,ep)
    assert O.qcheck(E,u,*dummy,empty,ep)
    assert not O.qcheck(E,O.mark(()),*dummy,z,ep)
    native+=3
cases=0
for n in range(10):
    for x in product((False,True),repeat=n):
        seen=False;out=[]
        for b in x:
            out.append(b if not seen else True);seen |= not b
        assert out.count(False)==int(False in x)
        for j,b in enumerate(x):
            if not b:
                assert out[:j]==list(x[:j]) and not out[j] and all(out[j+1:])
                break
        cases+=1
print('actual outer Q checks',native,'exact latch controls',cases)
