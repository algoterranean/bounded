"""Finite arithmetic and tag preservation controls only."""
from math import ceil,log2
count=0
open_tok='000';close='001';pos='010';neg='011';stroke='100';end='101'
def lit(i,s):return (pos if s else neg)+stroke*i+end
def taut(i):return open_tok+lit(i,1)+lit(i,0)+close
for J in range(2,17):
 X=taut(J)
 assert len(X)==6*J+18
 for K in range(1,17):
  d=(K-1).bit_length()
  for extra in range(0,27,3):
   n=len(X)+72+9*d+extra;D=n-len(X)-24-9*d
   i=next(i for i in range(3) if (D-24*i)%9==0 and D>=24*i)
   z=(D-24*i)//9
   tags=[]
   for j in range(K):
    bits=format(j,f'0{d}b') if d else ''
    tag=open_tok+lit(1,1)+lit(1,0)+''.join(lit(1,int(a)) for a in bits)+lit(1,1)*z+close+taut(1)*i
    assert len(X+tag)==n
    tags.append(tag)
   assert len(set(tags))==K
   for gap in range(1,J):
    Xp=open_tok+lit(J-gap,1)+lit(J+gap,0)+close
    Xm=open_tok+lit(J+gap,1)+lit(J-gap,0)+close
    assert len(Xp)==len(Xm)==len(X)
    assert len({Xp+t for t in tags})==len({Xm+t for t in tags})==K
    count+=1
print('PI-176 exact template/tag controls',count)
