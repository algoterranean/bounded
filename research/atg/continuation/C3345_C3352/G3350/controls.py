"""Actual historical positive first-record chains and economical FP
cap arithmetic; finite toy positive records, not a global Good/Bad model."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def cap(b,k,t):
    v=min(1,t);j=0
    while j<k and v<t:
        v=min(t,b*v);j+=1
    assert j<=t.bit_length() if t>0 else j==0
    return v

# Genuine same literal finite source code: empty raw -> YES at 5;
# nonempty raw -> ten complete read-only sweeps, then YES. The toy
# source is used ONLY on positively Val-checked raw inputs.
q=25;rows=[]
# states0 start,1 detect,2..4 empty delay, 5..24 forward/back pairs
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    mv=1
    if s==0:dest=1;mv=2
    elif s==1:
        if a==3:dest=2
        else:dest=5;mv=2
    elif s in (2,3):dest=s+1
    elif s==4:dest=q
    elif (s-5)%2==0:
        if a==3:dest=s+1;mv=0
        else:dest=s;mv=2
    else:
        if a==0:
            dest=q if s==24 else s+1;mv=1 if s==24 else 2
        else:dest=s;mv=0
    rows.append(N.Row(dest,tuple(w)+(mv,)+(1,)*5))
E=N.serialize(rows,q,5);P=N.parse(E,5);assert P is not None

def raw(C):return tuple(N.encode_formula(C))
def fullReceipt(F,w,degree,bad):
    assert N.raw_verify(F,w)
    q,table=P;M=N.Machine(F,5,q,lambda s,a,W:table[N.scan_index(s,a,W)])
    hist=[Q.snap(M)]
    while M.s<q:
        M.step();hist.append(Q.snap(M))
    assert M.s==q
    t=M.t;n=len(F);rec=Q.build(E,F,hist,degree,w)
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)*degree),Q.mark(()),rec,P)
    assert len(rec.trace)>=t
    # The same actual firstRecord cannot be certified timely at bad k:
    # build the natural capped rows; final row remains below elapsed.
    v=1;W=bytearray(Q.hot(t+1,v))
    for _ in range(bad):
        v=min(t,(n+2)*v);W.extend(Q.hot(t+1,v))
    W.append(1)
    assert v<t and not Q.check_clock(n,t,bad,W)
    assert cap(n+2,bad,t)==v
    return t,rec

# Actual first positive receipt insufficient for target B^d, but
# second cofinally larger actual raw input length pays composed power.
B=2;k=l=2;d=k*l
F1=raw([]);F2=raw([[(0,1)]])
t1,r1=fullReceipt(F1,(),d,k)
assert len(F1)+2>=B and B**k<t1<B**d
# Cutoff unary t1 is produced from actual supplied physical receipt.
u1=bytearray([1])*t1;assert len(u1)<=len(r1.trace)
assert len(F2)>=len(u1)
t2,r2=fullReceipt(F2,(1,),d,l)
assert cap(len(F2)+2,l,t2)<t2 and cap(B,d,t2)==B**d
T=cap(B,d,t2);paid=bytearray([1])*T;assert len(paid)<t2
assert len(paid)==16
print('actual chained positive receipts raw lengths',len(F1),len(F2),'elapsed',t1,t2,
      'degree',d,'bad comparators',k,l,'paid exact binary-degree power',T,'code bits',len(E))
print('actual firstRecord bits',len(r1.trace),len(r2.trace),'clipped clock bits',len(r1.clock),len(r2.clock),
      'accepted Q',2,'unsaturated clock rejects',2,'first cutoff actual unary bits',len(u1))
# Arbitrarily large binary exponent accepted by saturation comparator;
# no full power is formed to check a cap.
cnt=0;chain=0
for B,b,k,l in product(range(2,7),range(2,8),range(1,5),range(1,5)):
    if b<B:continue
    t=b**k+1;c=t+2;u=c**l+1
    for d in range(1,k*l+1):
        assert cap(b,k,t)<t and cap(c,l,u)<u
        assert cap(B,d,u)==B**d<u
        chain+=1
for B,k,t in product(range(2,9),range(0,10),range(1,60)):
    assert cap(B,k,t)==min(t,B**k)
    cnt+=1
for h in (20,100,1000,10000):
    assert cap(3,2**h+1,100003)==100003
print('exact chained comparisons',chain,'economical cap controls',cnt,'huge binary degree',4)
