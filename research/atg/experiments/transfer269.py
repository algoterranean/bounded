"""Grammar and witness/control arithmetic for D269; not a native proof."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import parse, V
# v1 grammar: clause open 000, literal sign 010/011, strokes 100, end 101, close 001.
def clause(ls):return '000'+''.join(('010' if s else '011')+'100'*i+'101' for s,i in ls)+'001'
def verifies(f,a):
    # Explicit literal decoding independent of simulator helper.
    ts=[f[i:i+3] for i in range(0,len(f),3)]; cs=[]; c=None; k=0
    while k<len(ts):
      if ts[k]=='000':c=[];k+=1
      elif ts[k]=='001':cs.append(c);k+=1
      else:
        bit=(ts[k]=='010'); k+=1; n=0
        while ts[k]=='100':n+=1;k+=1
        assert ts[k]=='101';k+=1;c.append((bit,n))
    return len(a)==max(i for c in cs for _,i in c) and all(any(a[i-1]==int(s) for s,i in c) for c in cs)
checks=0
for M in range(2,26):
 for d in range(1,M):
  for r in range(1,M+1):
   if d%r:continue
   for aM in (0,1):
    for sD in (False,True):
     for sR in (False,True):
      a=[0]*(M-1)+[aM]
      F=clause([(sD,M),(sR,M)])
      if not verifies(F,a):continue
      G=clause([(sD,M-d),(sR,M+d)])
      b=a+[0]*(d-1)+[int(sR)]
      assert len(F)==len(G) and verifies(G,b)
      assert V(F,"".join(map(str,a))) and V(G,"".join(map(str,b)))
      assert M-d+(d//r)*r==M!=M+d
      checks+=1
print('D269 same-clock stroke transfers',checks)
ins=0
for M in range(1,25):
 for g1 in range(1,M+1):
  for g2 in range(1,M+1):
   for aM in (0,1):
    for s1,s2 in [(False,False),(False,True),(True,False),(True,True)]:
     a=[0]*(M-1)+[aM]; F=clause([(s1,M),(s2,M)])
     if not verifies(F,a):continue
     G=clause([(s1,M+g1),(s2,M+g2)])
     b=a+[0]*max(g1,g2);b[M+g1-1]=aM;b[M+g2-1]=aM
     assert V(G,''.join(map(str,b))) and len(G)==len(F)+3*(g1+g2)
     assert M+g1+g2>M+max(g1,g2)
     ins+=1
print('D269 paired insertions',ins)
