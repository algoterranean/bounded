"""Native search packed-grid patch: old prefix chronology and exact frozen/live rows."""
from pathlib import Path
import sys, random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3411)

def encode(m,T):
    z=T+1
    r=list(Q.hot(m.q+2,m.s))+list(Q.hot(len(m.F)+2,m.h))
    for p in m.head:r+=list(Q.hot(z,p))
    for C in m.tapes:
        for p in range(z):r+=list(Q.be(C.get(p,0),2))
    r+=list(Q.hot(z,len(m.out)))+m.out+[0]*(z-len(m.out))
    return bytearray(r)

def decode(frame,i,q,T,F,step):
    p=0;z=T+1
    def take(k):
        nonlocal p
        x=frame[p:p+k];p+=k;return x
    s=Q.unhot(take(q+2)); h=Q.unhot(take(len(F)+2))
    H=[Q.unhot(take(z)) for _ in range(2)]
    if s is None or h is None or None in H or max(H)>i:return None
    tapes=[]
    for _ in range(2):
        C={}
        for j in range(z):
            v=Q.val(take(2))
            if v>2:return None
            if v:C[j]=v
        tapes.append(C)
    l=Q.unhot(take(z)); payload=take(z)
    if l is None or l>i or any(payload[l:]) or p!=len(frame):return None
    m=N.Machine(F,2,q,step);m.s=s;m.h=h;m.head=H;m.tapes=tapes;m.out=list(payload[:l]);m.t=i
    return m

live=freeze=patch=kept=checked=0
for seed in range(80):
    q=1+seed%7; T=q+4; F=tuple(rng.randrange(2) for _ in range(seed%13))
    rows=[N.Row(s+1,tuple(rng.randrange(3) for _ in range(6))) for s in range(q) for _ in range(36)]
    E=N.serialize(rows,q,2); P=N.parse(E,2);assert P is not None
    step=lambda s,a,w:P[1][N.scan_index(s,a,w)]
    m=N.Machine(F,2,q,step)
    rank=bytearray(x for j in range(q+2) for x in Q.be(j,N.width(q)))
    width=len(encode(m,T));B=len(rank)
    hist=rank+encode(m,T)+bytearray(rng.randrange(2) for _ in range(T*width))+bytearray([1])
    def row(W,i):return W[B+i*width:B+(i+1)*width]
    def prefix(W,k):
        global checked
        assert W[:B]==rank and W[-1]==1 and len(W)==B+(T+1)*width+1
        assert row(W,0)==encode(N.Machine(F,2,q,step),T)
        for i in range(k+1):
            old=decode(row(W,i),i,q,T,F,step);assert old is not None
            if i<k:
                s=old.s;old.step()
                assert encode(old,T)==row(W,i+1)
                checked+=1
    prefix(hist,0)
    for k in range(T):
        target=k+1;prev=hist[:];pre=decode(row(prev,k),k,q,T,F,step);assert pre is not None
        if pre.s>=q:freeze+=1
        else:live+=1
        pre.step()
        hist[B+target*width:B+(target+1)*width]=encode(pre,T)
        # SearchKeep exact rank/row preservation, including both output lanes.
        assert hist[:B]==prev[:B] and hist[-1]==prev[-1]
        for j in range(T+1):
            if j!=target:
                assert row(hist,j)==row(prev,j);kept+=width
        prefix(hist,k) # every old state/shape/transition remains valid
        prefix(hist,target) # current actual live/freeze step added
        patch+=1
print("actual native search grid patches",patch,"live",live,"freeze",freeze,
      "preserved non-target field bits",kept,"decoded prefix step comparisons",checked)
