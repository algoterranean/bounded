"""Exact G2012 outer packet assembly from independently produced paid native rows;
finite simple fixtures only, not a proof of global native compiler or PCM."""
from pathlib import Path
import sys,itertools
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def enc(C):return Q.mark(N.encode_formula(C))
def machine(yes):
    q=1
    rows=tuple(N.Row(q if yes else q+1,(0,)*5+(1,)*6) for _ in range(972))
    return N.serialize(rows,q,5),(q,rows)
def row_packet(F,b,d,assignment):
    E,ep=machine(b);q,rs=ep;raw=Q.unmark(F)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    # actual first-terminal trace computed once, then repacked not re-run.
    while M.s<q:
        M.step();rows.append(P.snap(M))
    t=M.t
    Z=P.pack(E,raw,rows);W=P.pack_clock(len(raw),t,d);u=Q.mark((1,)*d)
    p=P.Certificate(q,N.width(q),len(raw),t,d,b,Z,W,Q.mark(assignment))
    assert Q.fields(Q.packet(p))==[Q.intbits(t),bytearray([int(b)]),Z,W,Q.mark(assignment)]
    # d and t are source numeric names (paid unary), packet t is binary.
    old_d=Q.mark((1,)*d);old_t=Q.mark((1,)*t)
    u2=Q.mark((1,)*len(Q.unmark(old_d)))
    t2=len(Q.unmark(old_t));fields=[Q.intbits(t2),bytearray([int(b)]),Z,W,Q.mark(assignment)]
    new=Q.mark(b''.join(Q.frame(x) for x in fields))
    assert new==Q.packet(p) and u2==u
    return E,u,new,ep
forms=[((),True,()), # corrected below: contains an empty clause (UNSAT)
       ((),False,())]
cases=[((),True,()),(((),),False,()),
      ((((0,1),),),True,(1,)),
      ((((0,0),),((0,1),)),False,()),
      ((((2,1),(2,0)),),True,(0,0,1))]
checks=packets=bits=guards=0
for C,b,own in cases:
    F=enc(C);w=max((i for c in C for i,v in c),default=-1)+1
    for d in range(1,5):
        E,u,z,parsed=row_packet(F,b,d,own)
        assert Q.qcheck(E,u,F,b'',z,parsed)
        for a in [b'']+[Q.mark(a) for n in range(w+2) for a in itertools.product((0,1),repeat=n)]:
            assert Q.qcheck(E,u,F,a,z,parsed)
            qn=tuple(Q.wordnum(x) for x in (E,u,F,a,z));assert Q.qnum(*qn)
            checks+=1
        assert Q.qcheck(E,u,b'',b'',b'',parsed);guards+=1
        assert not Q.qcheck(E,b'',b'',b'',b'',parsed)
        bad=bytearray(z);bad[-1]=0;assert not Q.qcheck(E,u,F,b'',bad,parsed)
        packets+=1;bits+=len(z)
print('actual paid native packets',packets,'packet bits',bits,'qcheck/qnum challenge passes',checks,
      'unmarked raw valid-parameter guard',guards,'bad marked packet rejects',packets)
