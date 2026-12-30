"""Prime-2 matching algebra family, exact literal factors and field detector.
Separate from odd-prime field arithmetic; unified budget n=(3p+4)q."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3185_C3192/ROOT3191'))
from oddprime import Field,embed
class F4(Field):
 def __init__(self):
  self.p=2;self.q=4
  self.A=tuple(tuple(x^y for y in range(4))for x in range(4))
  def mul(a,b):
   z=(a if b&1 else 0)^((a<<1)if b&2 else 0)
   return z^7 if z&4 else z
  self.M=tuple(tuple(mul(x,y)for y in range(4))for x in range(4))
  self.N=tuple(range(4));self.I=tuple(0 if not x else next(y for y in range(1,4)if mul(x,y)==1)for x in range(4))
def family2(q):
 F=F4();n=10*q;k=11*q
 # (a+alpha b)(c+alpha d), alpha²=alpha+1.
 three=((1,0,1,0,1,1),(0,1,0,1,1,0),(1,1,1,1,0,1))
 two=((1,2,1,2,3,1),(1,3,1,3,2,1))
 dual=((1,0,1,0,1,0),(1,0,0,1,0,1),(0,1,1,0,0,1))
 assert F.cp(three,2)==F.cp(two,2)
 base=[];ext=[];a=[0]*n;b=[0]*n
 for i in range(3*q):
  pos=(2*i,2*i+1)
  base.extend(embed(w,n,pos)for w in (three if i<2*q else dual))
  ext.extend(embed(w,n,pos)for w in (two if i<2*q else dual))
  if i<2*q:a[pos[0]]=1;b[pos[1]]=1
  else:a[pos[1]]=1;b[pos[0]]=1
 fixed=tuple(base)
 for i in range(6*q,n):
  w=embed((1,1,1),n,(i,));base.append(w);ext.append(w);a[i]=1
 T=F.cp(base,n);assert T==F.cp(ext,n)and all(x<2 for x in T)
 assert len(base)==13*q and len(ext)==11*q and len(fixed)==9*q
 H=F.mm(F.inv(F.slice(T,n,a)),F.slice(T,n,b));r=F.rank(F.msub(F.mpow(H,2),H));assert r==5*q
 R=tuple(F.sub(x,y)for x,y in zip(T,F.cp(fixed,n)))
 assert all(R[(i*n+j)*n+h]==int(i==j==h and i>=6*q)for i,j,h in product(range(n),repeat=3))
 print('prime2 exact family q,n,R2,R4,detector,remaining slots',q,n,len(base),len(ext),r,k-len(fixed),flush=True)
 return T,tuple(ext),tuple(a),tuple(b),r
if __name__=='__main__':
 for q in (1,2,3):family2(q)
