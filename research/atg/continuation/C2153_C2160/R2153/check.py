from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
def capped(b,T,clock):
    v=1
    for _ in range(clock.bit_length()):v=min(T,b*v)
    return v
def rowbit(b,T,clock,index):return int(capped(b,T,clock)==index)
rows=bits=packets=degree=0
for b in range(2,7):
 for d in range(1,5):
  for T in range(1,min(80,b**d)+1):
   w=Q.pack_clock(b-2,T,d)
   assert Q.check_clock(b-2,T,d,w)
   for i in range(d+1):
    c=0 if i==0 else 1<<(i-1)
    rw=bytearray(rowbit(b,T,c,j) for j in range(T+1))
    assert rw==w[i*(T+1):(i+1)*(T+1)]
    rows+=1;bits+=T+1
   packets+=1
for j in range(1,5):
 for d in range(1,6):
  for L in range(1,8):
   for C in range(1,4):
    jc=1<<(j-1);u=(1<<(d+1))-1;lc=1<<(L-1);cc=1<<(C-1)
    v=(1<<(cc.bit_length()*(jc.bit_length()+(u>>1).bit_length()+lc.bit_length()+3)+1))-1
    assert Q.unmark(Q.mark((1,)*(C*(j+d+L+3))))==bytearray([1]*(C*(j+d+L+3)))
    assert v.bit_length()==C*(j+d+L+3)+1 and all((v>>k)&1 for k in range(v.bit_length()))
    degree+=1
print('original accepted packed clocks',packets,'exact paid row vectors',rows,'one-hot row bits',bits,'marked transformed degrees',degree)
