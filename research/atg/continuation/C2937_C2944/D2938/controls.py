"""Native globally-sound partial finite branches and actual Cook prefix inversion."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def code(mode):
    # stage0 empty true; stage6 empty formula and one empty clause.
    # outside these raw lengths loop, not false NO.
    q=9;loop=8;rows=[]
    for s in range(q):
      for a in range(4):
        for w in product(range(3),repeat=5):
            mv=1
            if s==0:ds,mv=1,2
            elif s==loop:ds=loop
            elif a==3:
                ds=q if s==1 and mode>=0 else q+1 if s==7 and mode==6 else loop
            elif s<7:ds,mv=s+1,2
            else:ds=loop
            rows.append(N.Row(ds,(*w,mv,1,1,1,1,1)))
    E=N.serialize(rows,q,5);p=N.parse(E,5);assert p==(q,tuple(rows))
    return E,p
C0,C6,Loop=map(code,(0,6,-1))
def run(c,F,cap):
    E,p=c;q,rows=p;M=N.Machine(F,5,q,lambda z,a,w:rows[N.scan_index(z,a,w)])
    hist=[Q.snap(M)]
    while M.s<q and M.t<cap:M.step();hist.append(Q.snap(M))
    return (None if M.s<q else M.s==q),hist
def raw(rows):return N.encode_formula(rows)

def generator(j):return C0 if j==4 else C6 if j==7 else Loop
for F,expected in [(raw([]),True),(raw([[]]),False)]:
    # Explicit round schedule discovers candidate even when j exceeds
    # input length; each mode only returns correct sign on its domain.
    found=None
    for cap in range(1,15):
      for j in range(cap+1):
        c=generator(j);v,h=run(c,F,cap)
        if v is not None:
            assert v==expected
            found=(cap,j,c,v,h);break
      if found:break
    cap,j,(E,p),v,h=found;assert j>len(F)
    rec=Q.build(E,F,h,9,() if v else None)
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)*9),Q.mark(()),rec,p)
    print('actual native sound partial candidate',j,'input length',len(F),'round',cap,'elapsed',rec.t,'trace bits',len(rec.trace),'sign',v)
F=raw([[(0,1)]])
assert all(run(c,F,20)[0] is None for c in (C0,C6,Loop))
print('out-of-window legal formula all three partial codes timeout')

# Triangular XOR permutation y=(x0,x0 xor x1,x1 xor x2).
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
def image(x):
    w=lift(x);return tuple(w[i] for i in outs)
G=[]
for z,(a,b) in enumerate(g,3):
    G.extend([[(a,1),(z,1)],[(b,1),(z,1)],[(a,0),(b,0),(z,0)]])
for w in product((0,1),repeat=width):
    assert N.raw_verify(raw(G),w)==(w==lift(w[:3]))
checks=0;maxraw=0
for x in product((0,1),repeat=3):
    y=image(x);p=()
    for i in range(3):
        f=G+[[(o,b)] for o,b in zip(outs,y)]+[[(j,b)] for j,b in enumerate(p+(0,))]
        F=raw(f);maxraw=max(maxraw,len(F));sat=False
        for z in product((0,1),repeat=3):
            w=lift(z)
            good=N.raw_verify(F,w)
            assert good==(image(z)==y and z[:i+1]==p+(0,))
            sat|=good;checks+=1
        p+=(0 if sat else 1,)
    assert image(p)==y and p==x
print('actual native XOR inversion',len(g),'NAND gates',2**width,'gate-assignment checks',checks,'prefix lift/projections, max raw bits',maxraw,'8 exactly recovered')
