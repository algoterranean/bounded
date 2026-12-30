from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
def bits(W): return bytearray((W>>i)&1 for i in range(W.bit_length()))
def canonical(q,b,y,T):
    a=1
    cap=2<<(q.bit_length()*y.bit_length())
    v=1
    for _ in range(q.bit_length()):
        for j in range(y.bit_length()):
            a+=(int(j==v)+1)*(1<<(a.bit_length()-1))
            assert a<cap
        v=min(T,b*v)
    return a
def paid(p,b,T):
    v=1
    for _ in range(p.bit_length()):
        v=min(T,b*v)
    return v
def checkeq(q,b,y,T,W):
    return W==canonical(q,b,y,T) and paid(q//2,b,T)==T
cases=accepts=0
for n in range(3):
 for d in range(1,3):
  for T in range(1,4):
   q=(1<<(d+1))-1;y=1<<T
   expected=canonical(q,n+2,y,T)
   # Every represented packet within correct width, all shorter words,
   # and one extra bit; both accepting and unsaturated endpoint cases.
   for W in range(1<<(expected.bit_length()+1)):
    x=Q.check_clock(n,T,d,bits(W))
    assert x==checkeq(q,n+2,y,T,W),(n,T,d,W)
    accepts+=x;cases+=1
print('old clock vs exact equation frame',cases,'acceptances',accepts)
# Real D2178 supplied-width example. Explicit carrier is obtained from a
# represented trace-length carrier (not elapsed binary magnitude alone).
q=524287;d=18;T=365;b=4;y=1<<365
W=canonical(q,b,y,T)
assert W.bit_length()==6955 and Q.check_clock(b-2,T,d,bits(W))
for i in [0,1,2,365,366,367,6952,6953,6954,6955]:
    assert not Q.check_clock(b-2,T,d,bits(W^(1<<i)))
print('actual degree',d,'elapsed',T,'clock bits',W.bit_length(),'10 corruptions rejected')
