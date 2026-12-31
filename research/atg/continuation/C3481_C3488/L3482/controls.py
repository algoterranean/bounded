"""Actual integrated O verifier rejection and binary carry controls."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
carry=K.ids[('fb',('carry',))]
outside=K.ids[('fb',('verify',N.tok('outside',cap=0,seen=0)))]
consume=K.ids[('fb',('consume_start',))]
status=K.ids[('fb_status',)]
def cand(w):return {0:2,**{j+1:x for j,x in enumerate(w)},len(w)+1:2}
def verify(F,w):
    M=N.Machine(F,5,q,K.row);M.s=outside;M.h=1;cells=cand(w);M.tapes[2]=cells.copy()
    while M.s not in (q,carry):
        assert M.t<12*(len(F)+len(w)+2)
        M.step()
    assert (M.s==q)==N.raw_verify(F,w)
    assert M.tapes[2]==cells
    if M.s==carry:assert M.head[2]==1
    return M.s==q,M.t
cases=accept=steps=0
for n in range(10):
 for F in product(range(2),repeat=n):
  for k in range(4):
   for w in product(range(2),repeat=k):
    v,t=verify(F,w);cases+=1;accept+=v;steps+=t
print("actual arbitrary short raw verifier",cases,"cases",accept,"YES",cases-accept,"carry",steps,"rows",flush=True)
rng=random.Random(3482);cases=steps=0
for width in range(17):
 for v in range(width,width+9):
  for p in (0,1):
   w=tuple(rng.randrange(2)for _ in range(width))
   F=N.encode_formula([[(v,p)]])
   ok,t=verify(F,w);assert not ok and t==3+6+3*width+3+width+1
   cases+=1;steps+=t
print("actual first short literal width=0..16",cases,"carry",steps,"rows",flush=True)
cases=rows=overflow=grow=increment=0
for n in range(8):
 for width in range(n+1):
  for w in product(range(2),repeat=width):
   M=N.Machine(tuple([0]*n),5,q,K.row);M.s=carry;M.h=1;M.tapes[2]=cand(w);M.head[2]=1
   M.tapes[3]={0:2,**{j:1 for j in range(1,n+1)},n+1:2};M.head[3]=width
   while M.s not in (consume,status):
    assert M.t<=2*width+5
    M.step()
   v=sum(x<<j for j,x in enumerate(w))
   if v+1<1<<width:
    assert M.s==consume and M.head[2]==width+1 and M.head[3]==width
    expected=tuple(((v+1)>>j)&1 for j in range(width));assert M.tapes[2]==cand(expected);increment+=1
   elif width<n:
    assert M.s==consume and M.head[2]==width+2 and M.head[3]==width+1
    assert M.tapes[2]==cand((0,)*(width+1));grow+=1
   else:
    assert M.s==status and M.tapes[0][0]==1 and M.head[3]==width+1
    assert M.tapes[2]==cand((0,)*width);overflow+=1
   cases+=1;rows+=M.t
print("actual next candidate arithmetic",cases,"cases",increment,"increment",grow,"grow",overflow,"exhaustion",rows,"rows")
