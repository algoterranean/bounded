from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,compile_portfolio
# A raw random-access virtual NO packet. Only exact static framing, known
# prefix rows and exact predicted NO elapsed are available. None = unknown.
def predicted_bit(q,n,d,T,rows,index):
    b=N.width(q);head=(q+2)*b
    stride=q+2+n+2+15*(T+1)
    LT=head+(T+1)*stride+1;LC=(d+1)*(T+1)+1
    it=Q.intbits(T)
    def trace_bit(i):
        if i<head:
            a,j=divmod(i,b);return N.bits(a,b)[j]
        if i==LT-1:return 1
        t,j=divmod(i-head,stride)
        if t>=len(rows):return None
        t0,s,h,H,C=rows[t];assert t0==t
        if j<q+2:return int(j==s)
        j-=q+2
        if j<n+2:return int(j==h)
        j-=n+2
        if j<5*(T+1):
            k,c=divmod(j,T+1);return int(c==H[k])
        j-=5*(T+1)
        k,c=divmod(j,2*(T+1));pos,bit=divmod(c,2)
        return N.bits(dict(C[k]).get(pos,0),2)[bit]
    def clock_bit(i):
        if i==LC-1:return 1
        k,c=divmod(i,T+1);v=1
        for _ in range(k):v=min(T,(n+2)*v)
        return int(v==c)
    fields=((len(it),lambda i:it[i]),(1,lambda i:0),(LT,trace_bit),(LC,clock_bit),(1,lambda i:1))
    for L,get in fields:
        if index<L:return 1
        if index==L:return 0
        index-=L+1
        if index<L:return get(index)
        index-=L
    assert index==0
    return 1

def projected_rows(E,F,u,z,h):
    c=Q.decode(E,F,u,z);assert c and h<=c.t
    q,T,n=c.q,c.t,c.n
    w=c.trace;pos=(q+2)*N.width(q);out=[]
    def take(k):
        nonlocal pos
        b=w[pos:pos+k];pos+=k;return b
    for t in range(h+1):
        s=P.unhot(take(q+2));p=P.unhot(take(n+2))
        H=tuple(P.unhot(take(T+1)) for _ in range(5))
        C=[]
        for k in range(5):
            tape=[]
            for j in range(T+1):
                b=P.val(take(2))
                if b:tape.append((j,b))
            C.append(tuple(tape))
        out.append((t,s,p,H,tuple(C)))
    return tuple(out)

def native(E,ep,u,F,assign=None,limit_prefix=None):
    q,rs=ep;raw=Q.unmark(F)
    m=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(m)]
    while m.s<q:
        if limit_prefix is not None and m.t==limit_prefix:return tuple(rows)
        m.step();rows.append(P.snap(m))
    assert limit_prefix is None
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),assign))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,tuple(rows),m.s==q

# Real same-code, same-width raw formulas, same early physical prefix, but
# differing literal-sign bit read after the marker yields distinct NO T.
q=10;rs=[]
for s in range(q):
    for a in range(4):
        if s==0:dst,m,bit=1,1,1
        elif s==1:dst,m,bit=2,1,1
        elif 2<=s<=7:dst,m,bit=s+1,2,0
        elif s==8:dst,m,bit=(q+1 if a==1 else 9),1,0
        else:dst,m,bit=q+1,1,0
        row=N.Row(dst,(0,0,0,0,bit,m,1,1,1,1,1))
        rs.extend([row]*243)
rs=tuple(rs);E=N.serialize(rs,q,5);ep=N.parse(E,5);u=Q.mark((1,)*4)
Fs=[enc([[(0,b)]]) for b in (0,1)]
prefixes=[];counts=[];qb=0
for f in Fs:
    z,rows,yes=native(E,ep,u,f);assert not yes
    h=2;early=native(E,ep,u,f,limit_prefix=h)
    assert early==projected_rows(E,f,u,z,h)
    known=unknown=0;T=len(rows)-1
    for i,bit in enumerate(z):
        v=predicted_bit(q,len(Q.unmark(f)),4,T,early,i)
        if v is None:unknown+=1
        else:assert v==bit;known+=1
    prefixes.append(early);counts.append((T,known,unknown,len(z)));qb+=len(z)
assert prefixes[0]==prefixes[1] and counts[0][0]!=counts[1][0]
print('actual same-code semantic prefix, distinct NO elapsed',counts,'packet bits',qb,flush=True)

# Actual toy prefix-repair candidate. Prefix is generated before any
# recovery, then immutable bit from tape4 is used as a candidate witness.
# Actual compiler is a known one-word Val scanner (not generic self-compiler).
def compile_demo(repair):
    # Prefix marker state 2, then either NO or actual literal assignment scanner.
    if repair:
        _,pep,_=compile_portfolio(((1,),));oldq,old=pep
    else:
        oldq=1;old=(N.Row(2,(0,)*5+(1,)*6),)*972
    q=2+oldq
    rr=[]
    rr.extend([N.Row(1,(0,0,0,0,1)+(1,)*6)]*972)
    rr.extend([N.Row(2,(0,0,0,0,1)+(1,)*6)]*972)
    rr.extend(N.Row(row.dest+2,row.actions) for row in old)
    E=N.serialize(tuple(rr),q,5);ep=N.parse(E,5)
    return E,ep,Q.mark((1,)*5)
def first(E):
    # Actual code dependence, tautology width1; invalid dummy first.
    copies=1+E.index(0)%2
    return enc([[(0,0),(0,1)]]*copies),bytearray()
def W2(F,rows):
    bit=dict(rows[-1][4][4])[0]
    return F,Q.mark((bit,))
for repair in (False,True):
    E,ep,u=compile_demo(repair);f,w=first(E)
    prefix=native(E,ep,u,f,limit_prefix=2)
    f2,w2=W2(f,prefix);assert f2==f and Q.val(f,w2)
    z,rows,yes=native(E,ep,u,f,(1,) if repair else None)
    assert prefix==projected_rows(E,f,u,z,2)
    assert Q.qcheck(E,u,f,w,z,ep)
    assert Q.qcheck(E,u,f2,w2,z,ep)==repair==yes
    z2,rows2,yes2=native(E,ep,u,f,(1,) if repair else None)
    assert z2==z and rows2==rows and yes2==yes
    print('actual prefix-recovery toy',repair,'first/repeat same raw',len(f),'Q bits',len(z),'steps',len(rows)-1,'later passes',yes,flush=True)
