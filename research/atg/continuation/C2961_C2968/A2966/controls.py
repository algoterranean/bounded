"""Literal dense conventional code and full zipper Q controls (not dynamic code generator)."""
from pathlib import Path
import sys
from itertools import product
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as NQ
N=NQ.N
def be(x,k):return tuple(N.bits(x,k))
def val(w):return NQ.val(w)
def dense(q,start,rows):
    return tuple([1]*q+[0])+be(start,N.width(q))+tuple(b for r,a,m in rows for b in be(r,N.width(q))+be(a,2)+be(m,2))+(1,)
def parse(E):
    if not E or E[-1]!=1 or any(x not in (0,1) for x in E):return None
    raw=E[:-1]
    try:q=raw.index(0)
    except ValueError:return None
    b=N.width(q);i=q+1
    if q==0 or len(raw)!=i+b+4*q*(b+4):return None
    start=val(raw[i:i+b]);i+=b
    if start>=q:return None
    R=[]
    for _ in range(4*q):
      r=val(raw[i:i+b]);a=val(raw[i+b:i+b+2]);m=val(raw[i+b+2:i+b+4]);i+=b+4
      if r>q+1 or m>2:return None
      R.append((r,a,m))
    return q,start,tuple(R)
def init(F,s):return s,(),F[0] if F else 2,tuple(F[1:])
def step(C,c):
    q,_,R=C;s,L,h,Rt=c
    if s>=q:return c
    s,w,m=R[4*s+h]
    if m==0:return s,L[1:],L[0] if L else 2,(w,)+Rt
    if m==2:return s,(w,)+L,Rt[0] if Rt else 2,Rt[1:]
    return s,L,w,Rt
def wire(C,c):
    s,L,h,R=c
    return (be(s,N.width(C[0])),tuple(z for x in L for z in be(x,2)),be(h,2),tuple(z for x in R for z in be(x,2)))
def hist(C,F,t):
    c=init(F,C[1]);rs=[wire(C,c)]
    for _ in range(t):c=step(C,c);rs.append(wire(C,c))
    return rs
def check(E,F,u,challenge,t,d,yes,rs,W,assign):
    C=parse(E)
    if C is None or not t or not d or u!=tuple([1]*d+[1]) or len(rs)!=t+1:return False
    c=init(F,C[1])
    for i,r in enumerate(rs):
        if r!=wire(C,c):return False
        if i<t:
            if c[0]>=C[0]:return False
            c=step(C,c)
    return c[0]==C[0]+int(not yes) and NQ.check_clock(len(F),t,d,W) and (N.raw_verify(F,assign) if yes else not N.raw_verify(F,challenge))
tests=bad=rows=bits=0
for yes,F in [(True,tuple(N.encode_formula([]))),(False,tuple(N.encode_formula([[]])))]:
    for move in (0,1,2):
      q=3;R=tuple((min(s+1,q)+int(s==2 and not yes),h,move) for s,h in product(range(q),range(4)))
      E=dense(q,0,R);C=parse(E);assert C==(q,0,R)
      rs=hist(C,F,3);W=NQ.pack_clock(len(F),3,2)
      # empty formula clock base2 and d2 pays actual t=3.
      assert check(E,F,(1,1,1),(),3,2,yes,rs,W,())
      tests+=1;rows+=len(rs);bits+=len(E)+sum(sum(map(len,r)) for r in rs)+len(W)
      for i in range(len(rs)):
        corrupted=list(rs);r=list(corrupted[i]);r[0]=tuple([1-r[0][0]])+r[0][1:];corrupted[i]=tuple(r)
        assert not check(E,F,(1,1,1),(),3,2,yes,corrupted,W,());bad+=1
      assert not check(E,F,(1,1,1),(),4,2,yes,hist(C,F,4),NQ.pack_clock(len(F),4,2),());bad+=1
print('ordinary dense code exact and full signed packets',tests,'rows',rows,'physical bits',bits,'tamper/late halt rejects',bad)
