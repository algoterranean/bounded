"""Actual native positive referee receipts with a base-two physical word;
finite source fixture, not full universal O execution."""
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
    assert j<=t.bit_length()
    return v
def paid(b,d,w):
    return cap(b,d,len(w)+1)==len(w)

# Fixed actual scan-to-YES code with six extra delay transitions.
# This toy code is ONLY used with independent actual positive Val,
# and deliberately NOT claimed globally sound or universally optimal.
q=7
E=N.serialize([N.Row(1 if a==3 else 0,tuple(w)+(2,)+(1,)*5)
               if s==0 else N.Row(s+1,tuple(w)+(1,)*6)
               for s in range(q) for a in range(4)
               for w in product(range(3),repeat=5)],q,5)
P=N.parse(E,5);assert P is not None

def candidate(d,X,i,pre):
    # Actual prior native receipt fields affect later raw and witness.
    z=sum(sum(r.trace[j]for j in range(0,len(r.trace),max(1,len(r.trace)//17)))+
          sum(r.clock[j]for j in range(0,len(r.clock),max(1,len(r.clock)//9)))
          for r in pre if r is not None)
    if i==0:return tuple(N.encode_formula([])),()
    bit=(d+i+z+len(X))&1
    C=[[(0,bit)],[(0,bit if i%3!=1 else 1-bit)]]
    w=(bit if i%3!=2 else 1-bit,)
    return tuple(N.encode_formula(C)),w

def actual(F):
    q,table=P;M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<q:
        M.step();hist.append(Q.snap(M))
    assert M.s==q and M.t==len(F)+8
    return hist

valid=invalid=late=corrupt=adapt=paidbits=tracebits=clockbits=0
for d in (1,2,3,4,5,8,12,14):
    X=bytearray(2**d)  # literally supplied word, not only numeric length
    assert paid(2,d,X) and not paid(2,d,X+b'\x00')
    paidbits+=len(X);pre=[]
    for i in range(7):
        F,w=candidate(d,X,i,pre)
        adapt+=int(i>0 and (F,w)!=candidate(d,X,i,[]))
        if not N.raw_verify(F,w):
            invalid+=1;pre.append(None);continue
        hist=actual(F);t=len(hist)-1
        if cap(len(F)+2,d,t)<t:
            # Genuine actual first record but deadline does not pay it;
            # for the small target empty raw at d=1,2 this is expected.
            trace=Q.pack(E,F,hist)
            assert Q.check_trace(E,Q.mark(F),t,trace,True,P)
            v=1;clock=bytearray(Q.hot(t+1,v))
            for _ in range(d):
                v=min(t,(len(F)+2)*v);clock.extend(Q.hot(t+1,v))
            clock.append(1)
            assert not Q.check_clock(len(F),t,d,clock)
            assert d<3;late+=1;pre.append(None);continue
        rec=Q.build(E,F,hist,d,w)
        assert Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(()),rec,P)
        rec.clock.pop();assert not Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(()),rec,P);rec.clock.append(1)
        corrupt+=1;valid+=1;tracebits+=len(rec.trace);clockbits+=len(rec.clock);pre.append(rec)
    if d>=3:
        for i,r in enumerate(pre):
            F,w=candidate(d,X,i,pre[:i])
            assert not N.raw_verify(F,w) if r is None else Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(()),r,P)
    print('physical base2 word',len(X),'degree',d,'valid timely rows',sum(r is not None for r in pre))
print('actual native accepted receipts',valid,'invalid-Val dummy',invalid,'real late small input',late,
      'corrupt rejects',corrupt,'adaptive changes',adapt,'paid bits',paidbits,'trace',tracebits,'clock',clockbits,'source code',len(E))
# Actual physically produced QP-size exact powers from two supplied
# words using binary exponent guard; theorem scale not tested by small
# controls alone.
count=0;outbits=0
for B,d in product(range(2,10),range(1,6)):
    X=bytearray(2**d);Y=bytearray(B)
    assert paid(2,d,X)
    Nsize=max(len(X),len(Y))
    T=B**d
    assert T<=2**(Nsize.bit_length()**2)
    out=bytearray(T)
    assert paid(B,d,out)
    assert not paid(B,d,out+b'\x00')
    count+=1;outbits+=len(out)
print('physical base2 + base QP constructor controls',count,'exact output bits',outbits,'wrong paid length reject',count)
# The exact intermediate-size domination failure is numeric only,
# not a claim about actual O performance.
for m in range(3,11):
    d=2**m
    assert (d*d+2)**d < 2**(d*d)
print('intermediate-size numeric budget gaps',8)
