"""Actual native paid trace selector: calibration only, no complexity lower bound."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
q=2;rs=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    if a==3:
        d=q if s==1 else q+1;im=1
    else:
        d=s^int(a==2);im=2
    rs.append(N.Row(d,(0,)*5+(im,)+(1,)*5))
rs=tuple(rs);E=N.serialize(rs,q,5);ep=N.parse(E,5);assert ep==(q,rs)
def actual(x):
    m=N.Machine(x,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    h=[P.snap(m)]
    while m.s<q:m.step();h.append(P.snap(m))
    return h
def candidate(x,tag,a):
    # Build known parity trace by direct prefix function, not physical simulator.
    # Candidate valid only on one tag and matching numeric advice.
    n=len(x);T=n+2
    h=[(0,0,0,(0,)*5,((),)*5)]
    for t in range(1,T):
        state=sum(x[:t-1])%2
        h.append((t,state,t,(0,)*5,((),)*5))
    yes=bool(sum(x)%2)
    h.append((T,q if yes else q+1,n+1,(0,)*5,((),)*5))
    if tag!=x[0] or a!=sum(x):
        t,s,p,H,c=h[1]
        h[1]=t,s^1,p,H,c
    return P.pack(E,x,h),yes
count=valid=bad=bits=0
for n in range(1,7):
 for x in product((0,1),repeat=n):
    real=actual(x);T=len(real)-1;assert T==n+2
    realz=P.pack(E,x,real);results=[]
    for i,a in product(range(2),range(T+1)):
        word,yes=candidate(x,i,a)
        ok=P.check_trace(E,P.mark(x),T,word,yes,ep)
        assert ok==(i==x[0] and a==sum(x))
        if ok:
            assert word==realz;results.append((word,yes));valid+=1;bits+=len(word)
        else:bad+=1
    assert len(results)==1 and results[0][1]==bool(sum(x)%2)
    count+=1
print('actual literal parity-source code bits',len(E),'inputs',count,'valid chosen traces',valid,
      'rejected advice/candidate pairs',bad,'chosen trace bits',bits)
