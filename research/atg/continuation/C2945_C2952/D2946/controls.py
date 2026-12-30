"""Actual first wrong native prefix query and injective output header."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Actual 3-bit permutation by triangular XOR, with fixed output wire copies.
g=[]
def nand(a,b):
    g.append((a,b));return 3+len(g)-1
def xor(a,b):
    t=nand(a,b);return nand(nand(a,t),nand(b,t))
outs=(0,xor(0,1),xor(1,2));width=3+len(g)
def lift(x):
    w=list(x)
    for a,b in g:w.append(1-(w[a]&w[b]))
    return tuple(w)
def f(x):
    w=lift(x);return tuple(w[i] for i in outs)
G=[]
for z,(a,b) in enumerate(g,3):G.extend([[(a,1),(z,1)],[(b,1),(z,1)],[(a,0),(b,0),(z,0)]])
def query(x,i):
    y=f(x);rows=G+[[(o,b)] for o,b in zip(outs,y)]+[[(j,b)] for j,b in enumerate(x[:i]+(0,))]
    return N.encode_formula(rows)
def code(v):
    ds=0 if v is None else 1 if v else 2
    E=N.serialize([N.Row(ds,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
    p=N.parse(E,5);assert p
    return E,p
def cap(c,F,horizon=3):
    E,p=c;q,rows=p;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[Q.snap(M)]
    while M.s<q and M.t<horizon:M.step();h.append(Q.snap(M))
    return (None if M.s<q else M.s==q),h
allx=list(product((0,1),repeat=3));images={f(x) for x in allx};assert len(images)==len(allx)
for v in (True,False,None):
    c=code(v);E,p=c;bad={};succ=0;rejected=0;dummy_only=0
    for x in allx:
        for i in range(3):
            F=query(x,i);sign,h=cap(c,F)
            # actual permutation true query iff x_i=0
            ws=[lift(z) for z in allx if N.raw_verify(F,lift(z))]
            assert bool(ws)==(x[i]==0)
            if sign is not None and sign==(x[i]==0):continue
            # first wrong/timeout query: all prior prefixes exactly x.
            assert F not in bad;bad[F]=(x,i)
            if sign is False:
                rec=Q.build(E,F,h,2)
                w=lift(x);assert N.raw_verify(F,w)
                assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,p)
                assert not Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(w),rec,p)
                dummy_only+=1;rejected+=1
            elif sign is True:
                for w in map(lift,allx):
                    rec=Q.build(E,F,h,2,w)
                    assert not Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,p)
                    rejected+=1
            else:
                assert all(z[1]<p[0] for z in h)
            break
        else:succ+=1
    assert len(bad)+succ==len(allx)
    print('native code sign',v,'success',succ,'injectively distinct first bad raws',len(bad),'actual record rejects',rejected,'NO dummy passes but actual Val challenge rejects',dummy_only)
