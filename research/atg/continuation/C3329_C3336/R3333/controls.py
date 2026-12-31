"""Actual historical clock and initial/terminal row random access;
fixed-time cleaned finite trie fixture, not the full O watchdog compiler."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def make(mapping):
    pref={()}
    for s in mapping:pref.update(s[:i]for i in range(len(s)+1))
    p=sorted(pref,key=lambda x:(len(x),x));idx={x:i+1 for i,x in enumerate(p)}
    ry=len(p)+1;rn=ry+1;loop=rn+1;q=loop+1;rows=[]
    for s in range(q):
        for a in range(4):
            for _ in range(3**5):
                mv=1
                if s==0 and a==0:ds=idx[()];mv=2
                elif s in (ry,rn):
                    if a==0:ds=q if s==ry else q+1
                    else:ds=s;mv=0
                elif s==loop or s==0:ds=loop
                else:
                    k=p[s-1]
                    if a in (1,2) and k+(a-1,) in idx:ds=idx[k+(a-1,)];mv=2
                    elif a==3 and k in mapping:ds=ry if mapping[k] else rn;mv=0
                    else:ds=loop
                rows.append(N.Row(ds,(0,)*5+(mv,)+(1,)*5))
    E=N.serialize(rows,q,5);return E,N.parse(E,5)

def clip(n,t,i):
    v=1
    for _ in range(min(i,t.bit_length()+1)):
        v=min(t,(n+2)*v)
        if v==t:break
    return v

def vclock(n,t,d,k):
    if k==(d+1)*(t+1):return 1
    assert 0<=k<(d+1)*(t+1)
    i,j=divmod(k,t+1)
    return int(j==clip(n,t,i))

def vtrace(q,n,t,yes,k):
    b=N.width(q);hdr=(q+2)*b;row_len=q+2+n+2+15*(t+1);size=hdr+(t+1)*row_len+1
    assert 0<=k<size
    if k==size-1:return 1
    if k<hdr:
        i,j=divmod(k,b)
        return (i>>(b-j-1))&1
    i,j=divmod(k-hdr,row_len)
    if i not in (0,t):raise ValueError('intermediate row unavailable')
    state=0 if i==0 else q if yes else q+1
    if j<q+2:return int(j==state)
    j-=q+2
    if j<n+2:return int(j==0)
    j-=n+2
    if j<5*(t+1):return int(j%(t+1)==0)
    return 0

def check(E,p,F,yes,w):
    q,rows=p;m=N.Machine(F,5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
    hist=[Q.snap(m)]
    while m.s<q:
        m.step();hist.append(Q.snap(m))
    n=len(F);t=m.t;assert t==2*n+3 and m.h==0 and tuple(m.head)==(0,)*5 and all(not any(z.values()) for z in m.tapes), (t,n,m.h,m.head,m.tapes)
    rec=Q.build(E,F,hist,2,w);assert rec.yes==yes
    u=Q.mark((1,1))
    if yes:assert Q.check_q(E,Q.mark(F),u,Q.mark(()),rec,p)
    else:assert Q.check_q(E,Q.mark(F),u,Q.mark(()),rec,p)
    if not yes:assert not Q.check_q(E,Q.mark(F),u,Q.mark(w),rec,p)
    for k,c in enumerate(rec.clock):assert vclock(n,t,2,k)==c
    hdr=(q+2)*N.width(q);row=q+2+n+2+15*(t+1)
    idx=list(range(hdr+row))+list(range(hdr+t*row,len(rec.trace)))
    for k in idx:assert vtrace(q,n,t,yes,k)==rec.trace[k]
    try:vtrace(q,n,t,yes,hdr+row);assert False
    except ValueError:pass
    return t,len(rec.clock),len(idx)
count=[0]*3
for w in [(1,),(1,0),(1,0,1)]:
    f=tuple(N.encode_formula([[(i,b)]for i,b in enumerate(w)]))
    w2=tuple(1-b for b in w)
    g=tuple(N.encode_formula([[(i,b)]for i,b in enumerate(w2)]))
    assert len(f)==len(g) and f!=g
    E,p=make({f:True,g:False})
    a=check(E,p,f,True,w);b=check(E,p,g,False,w2)
    for i in range(3):count[i]+=a[i]+b[i]
    # actual fixed timing independent of sign, all heads/tapes blank.
    assert a==b
    print('native cleaned timed verdict pair width',len(w),'raw length',len(f),
          'same time,clock bits,virtual trace checks',a)
print('native six cleaned transcripts; total t,clock payload,virtual trace bit checks',count)
# Huge binary time/degree virtual positions, never materialize those words.
for k in (20,100,1000):
    t=2**k+3;d=2**(k+3);n=7
    assert vclock(n,t,d,1)==1
    assert vclock(n,t,d,d*(t+1)+t)==1
    assert vclock(n,t,d,d*(t+1)+t-1)==0
    assert vclock(n,t,d,(d+1)*(t+1))==1
print('huge virtual clock pointer checks',12)
