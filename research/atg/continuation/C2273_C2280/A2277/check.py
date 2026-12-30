from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str((cont/'C2009_C2016/G2012').resolve()))
from outer import *
from itertools import product
p=cont/'C2009_C2016/G2012/check.py'
D={'__file__':str(p.resolve())};exec(p.read_text().split('ct=dict')[0],D)
n=reject=total=0
for q,yes in product((1,2,3),(False,True)):
 E=D['machine'](q,yes);ep=N.parse(E,5)
 F=N.encode_formula([[(0,1)]]) if yes else N.encode_formula([[]])
 Fm=mark(F);ch=mark((1,)) if yes else bytearray()
 for d in (1,4,16,64):
  U=mark((1,)*d);rec=D['make'](E,F,d,(1,) if yes else None);z=packet(rec)
  assert len(rec.clock)==(d+1)*(rec.t+1)+1
  assert qcheck(E,U,Fm,ch,z,ep)
  assert not qcheck(E,mark((1,)*(d+1)),Fm,ch,z,ep);reject+=1
  n+=1;total+=len(rec.clock)
print('actual unary-clock QP-route shape controls',n,'accepted',reject,'wrong-degree rejects',total,'clock bits')
count=0
for h,C,k in product((1,2,3,4),(2,3,4),range(7)):
 q=C**(k+1);Aexp=(C**(k+1)-1)//(C-1)*3
 # x=L_h(m)=2^r; compare (2^Aexp)x^q < 2^x without building towers.
 r=1
 while Aexp+q*r>=1<<r:r+=1
 for rr in (r+1,r+2,r+4):
  assert Aexp+q*rr < (1<<rr);count+=1
print('iterated-log envelope exact comparison controls',count)
