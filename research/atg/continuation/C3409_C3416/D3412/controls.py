"""Actual selected native search plans, work/output reconstruction and terminal freeze."""
from pathlib import Path
import sys, random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
g=random.Random(3412)
live=freeze=zero_left=right_clamp=0
output=[0,0,0];terminal=[0,0];rows=0
for k in range(180):
    q=1+k%7; T=19+q; F=tuple(g.randrange(2) for _ in range(k%13))
    # Every genuine selected row may depend on all observed symbols.
    # Last live state enters either physical terminal sign; earlier
    # states may loop once via varying row commands, yielding real revisits.
    table=[]
    for s in range(q):
        for a in range(4):
            for w0 in range(3):
                for w1 in range(3):
                    dest=(s+1 if s+1<q else q+k%2)
                    if s and a==0 and w0==2:dest=s-1
                    table.append(N.Row(dest,tuple(g.randrange(3) for _ in range(6))))
    raw=N.serialize(table,q,2); parsed=N.parse(raw,2); assert parsed is not None
    assert parsed[0]==q and list(parsed[1])==table
    read=lambda s,a,w: parsed[1][N.scan_index(s,a,w)]
    M=N.Machine(F,2,q,read)
    for i in range(T):
        oldS=M.s; oldH=M.h; oldP=tuple(M.head); oldC=tuple(dict(x) for x in M.tapes); oldO=tuple(M.out)
        if oldS>=q:
            M.step();assert (M.s,M.h,tuple(M.head),tuple(dict(x) for x in M.tapes),tuple(M.out))==(oldS,oldH,oldP,oldC,oldO)
            freeze+=1
            continue
        a=N.read_input(F,oldH)
        w0,w1=(oldC[j].get(oldP[j],0) for j in (0,1))
        r=36*oldS+9*a+3*w0+w1
        assert r==N.scan_index(oldS,a,(w0,w1))<36*q
        cmd=table[r]; x0,x1,im,m0,m1,out=cmd.actions
        predP=tuple(N.move(p,m) for p,m in zip(oldP,(m0,m1)))
        predH=min(len(F)+1,N.move(oldH,im));predC=[{**oldC[j],oldP[j]:x} for j,x in enumerate((x0,x1))]
        predO=oldO+(() if out==0 else (int(out==2),))
        assert all(p<=i+1 for p in predP) and len(predO)<=i+1
        M.step()
        assert (M.s,M.h,tuple(M.head),tuple(dict(x) for x in M.tapes),tuple(M.out))==(cmd.dest,predH,predP,tuple(predC),predO)
        # The paid packed row owns both actual trit bits and one-hot heads;
        # old symbols are unchanged outside the written head positions.
        for j in (0,1):
            assert sum(Q.hot(T+1,predP[j]))==1
            for p in range(T+1):
                expected=(x0,x1)[j] if p==oldP[j] else oldC[j].get(p,0)
                assert Q.be(M.tapes[j].get(p,0),2)==Q.be(expected,2);rows+=2
        for p in range(T+1):
            newbit=(p<len(oldO) and oldO[p]) or (p==len(oldO) and out==2)
            assert bool(newbit)==bool(M.out[p] if p<len(M.out) else 0);rows+=1
        zero_left+=sum(p==0 and m==0 for p,m in zip(oldP,(m0,m1)))
        right_clamp+=int(oldH==len(F)+1 and im==2)
        output[out]+=1;live+=1
        if M.s>=q:terminal[M.s-q]+=1
assert all(output) and all(terminal)
print('actual parsed native machine tables',180,'selected live steps',live,'frozen slots',freeze,
      'work/output bit checks',rows,'silent/zero/one',output,'terminal signs',terminal,'left clamp',zero_left,'input right clamp',right_clamp)
