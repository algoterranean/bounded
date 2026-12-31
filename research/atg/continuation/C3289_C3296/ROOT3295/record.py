"""Actual native physical marked record body with the compact C1 predicate
substituted; the tuple shape is the archived G2004 shape."""
from dataclasses import replace
from pathlib import Path
import sys
RDIR=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(RDIR/'C2001_C2008/G2004'))
import packed_q as Q
from canon3295 import *

def check_c1(E,Fm,u,ch,rec):
    F=Q.unmark(Fm);degree=Q.unmark(u);parsed=Q.N.parse(E,5)
    if F is None or degree is None or not degree or len(degree)!=rec.d or not all(x==1 for x in degree) or parsed is None:return False
    q,_=parsed
    if (rec.q,rec.b,rec.n)!=(q,Q.N.width(q),len(F)):return False
    if not Q.check_trace(E,Fm,rec.t,rec.trace,rec.yes,parsed) or not Q.check_clock(len(F),rec.t,rec.d,rec.clock):return False
    v=compact_verify_width1(Fm,rec.assignment if rec.yes else ch,True)
    return v if rec.yes else not v

def normalize(E,Fm,u,ch,rec):
    if not check_c1(E,Fm,u,ch,rec):return None
    a=repeat_cp(Fm,local_cp(Fm,rec.assignment)) if rec.yes else W.mark(())
    z=replace(rec,assignment=bytearray(a))
    assert check_c1(E,Fm,u,ch,z)
    return z

def machine(yes):
    return Q.N.serialize([Q.N.Row(1 if yes else 2,(0,)*5+(1,)+(1,)*5)for _ in range(4*3**5)],1,5)

if __name__=='__main__':
    F,w=toy_base();j=3;C=to_compact(F,j);Cword=compact_parse(C,True);T,d,k,j=Cword
    v=up(F,w,j);ws=W.parseframes(W.unmark(v),3);ts=[parse_train(t,k,d[a],j,1)for a,t in enumerate(ws)]
    for r in range(j):
        for a,t in enumerate(ts):t.layers[r]={(i,x):t.layers[r][((i+r+1)%k,x)]for i in range(k)for x in range(d[a])}
    vperm=compact_witness(ts,d,k,j);Fraw=Q.unmark(bytearray(C));Fm=bytearray(C);u=Q.mark((1,1));ch=Q.mark(())
    for yes in (True,False):
        E=machine(yes);q,rows=Q.N.parse(E,5);M=Q.N.Machine(Fraw,5,q,lambda s,a,w:rows[Q.N.scan_index(s,a,w)])
        R=[Q.snap(M)];M.step();R.append(Q.snap(M))
        c=Q.build(E,Fraw,R,2,W.unmark(vperm) if yes else (1,0,1))
        z=normalize(E,Fm,u,ch,c)
        assert z is not None and z.trace==c.trace and z.clock==c.clock and z.t==c.t and z.assignment!=c.assignment
        print('actual compact Q body',yes,'raw',len(Fraw),'trace',len(z.trace),'clock',len(z.clock),'canonical assignment',len(z.assignment),flush=True)
