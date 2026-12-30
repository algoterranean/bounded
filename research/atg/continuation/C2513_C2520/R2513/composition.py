"""Actual ER proof of *receipt-only* composition over free selector/row bits.
No source formula constraints or previous row refutations available.
"""
import sys,json,itertools
from ring_to_er import ER,Arith,Builder,Compiler,R,C,A,M,S,power,writeproof

def scalar_builder(p,k):
 b=Builder(3,p**(2*k));s,u,v=map(R,range(3));a=S(C(1),s)
 return b,M(A(M(a,u),M(s,v)),power(A(M(a,C(18)),M(s,C(12))),k))

def run(k,path):
 er=ER([],3);zs=[];bitsets=[]
 for p in (2,3):
  b,term=scalar_builder(p,k);c=Compiler(b,er);vec=c.expr(term);zs.append(vec.flags[0]);bitsets.append(vec.bits)
 s,u,v=1,2,3;b2=er.And(-s,u);b3=er.And(s,v);res=er.Or(b2,b3)
 # Prove each exclusion independently of the other place's terminal scalar.
 # RUP leaf cases split only the other free row bit.
 for z,b,other in ((zs[0],b2,v),(zs[1],b3,u)):
  for l in (other,-other):er.rup((-z,-b,-l))
  er.rup((-z,-b))
 term=er.rup((-zs[0],-zs[1],-res))
 size=writeproof(er,path,term,(-zs[0],-zs[1],-res),{'k':k,'moduli':[2**(2*k),3**(2*k)],'receipt_zero_lits':zs,'residual_lit':res,'scalar_bits':bitsets})
 print('composition',k,'ER records',len(er.rec),'bytes',size,'stats',dict(er.stats),flush=True)
 # exact necessity relative to these *free row bits*, not ordinary CNF lower bound
 def scalar(s,u,v):return ((1-s)*u+s*v)*(18 if s==0 else 12)**k
 for s,u,v in itertools.product((0,1),repeat=3):
  a=scalar(s,u,v);truth=(1-s)*u+s*v
  assert (a%2**(2*k)==0 and a%3**(2*k)==0)==(truth==0)
  assert a%2**k==0 and a%3**k==0
 assert scalar(0,1,0)%3**(2*k)==0 and scalar(0,1,0)%2**(2*k)!=0
 assert scalar(1,0,1)%2**(2*k)==0 and scalar(1,0,1)%3**(2*k)!=0
 for p,w in ((2,18),(3,12)):
  # Q=1: at raised precision, any p^j (j<k) fails after weighted scale.
  assert w**k*p**k%p**(2*k)==0
  for j in range(k):assert w**k*p**j%p**(2*k)!=0
 print('controlled receipt necessity and precision witnesses PASS (8 free assignments plus 2k exponent checks)')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
