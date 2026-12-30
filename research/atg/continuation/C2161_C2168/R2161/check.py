from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
def append(a,t):
    return a+(t+1)*(1<<(a.bit_length()-1))
def recurrence(b,T,n):
    v=1
    for i in range(n):v=min(T,b*v)
    return v
def serialize(q,b,y,T):
    cap=2<<(q.bit_length()*y.bit_length())
    a=1
    for i in range(q.bit_length()):
        for j in range(y.bit_length()):
            next_a=append(a,int(j==recurrence(b,T,i)))
            a=next_a if next_a<=cap else 0
            assert a>0
    return a
def unpack(a):
    return bytearray((a>>i)&1 for i in range(a.bit_length()))
cases=bits=accepted=0
for b in range(2,7):
 for d in range(0,5):
  for T in range(1,81):
   q=(1<<(d+1))-1;y=1<<T
   a=serialize(q,b,y,T)
   w=bytearray()
   for i in range(d+1):w.extend(int(j==recurrence(b,T,i)) for j in range(T+1))
   w=Q.mark(w)
   assert unpack(a)==w and a.bit_length()==(d+1)*(T+1)+1
   assert a==serialize(1<<d,b,(1<<(T+1))-1,T)
   cases+=1;bits+=len(w)
   if d>0 and T<=b**d:
    old=Q.pack_clock(b-2,T,d)
    assert old==w and Q.check_clock(b-2,T,d,w)
    accepted+=1
print('rectangles',cases,'physical bits including markers',bits,'original accepted packed clocks',accepted)
