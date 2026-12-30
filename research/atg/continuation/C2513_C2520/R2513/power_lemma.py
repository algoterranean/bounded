"""Nonvacuous standalone paid-divisibility proof; Q is free sum of two bits.
No prior contradiction. Primitive source rules from ring_to_er."""
import sys,json
from ring_to_er import *

def shuffle(b,a,x,c,y):
 # (a*x)*(c*y)=a*(x*(c*y))=a*((x*c)*y)
 # =a*((c*x)*y)=a*(c*(x*y))=(a*c)*(x*y)
 inner=b.chain(b.sym(b.ax('ma',x,c,y)),b.L('m',b.ax('mc',x,c),y),b.ax('ma',c,x,y))
 return b.chain(b.ax('ma',a,x,M(c,y)),b.R('m',a,inner),b.sym(b.ax('ma',a,c,M(x,y))))

def build(p,k):
 w=18 if p==2 else 12;B=Builder(2,p**(2*k));Q=A(R(0),R(1));pq=M(C(p),Q)
 powpq=one;powq=one;h=B.sym(B.ax('mo',one)) # 1 = 1*1
 for j in range(k):
  qnew=M(powq,Q);new=M(powpq,pq)
  h=B.chain(B.L('m',h,pq),shuffle(B,C(p**j),powq,C(p),Q),
    B.L('m',B.local([],M(C(p**j),C(p)),C(p**(j+1))),qnew))
  powpq=new;powq=qnew
 assert B.get(h)==(power(pq,k),M(C(p**k),power(Q,k)))
 weighted=M(C(w**k),powpq)
 term=B.chain(B.R('m',C(w**k),h),B.sym(B.ax('ma',C(w**k),C(p**k),powq)),
   B.L('m',B.local([],M(C(w**k),C(p**k)),zero),powq),B.ax('mc',zero,powq),B.ax('mz',powq))
 assert B.get(term)==(weighted,zero)
 return B,term,w

def run(p,k,path):
 B,t,w=build(p,k);E=ER([],B.n);c=Compiler(B,E);out,used=c.compile(t);term=E.rup((out.flags[0],));size=writeproof(E,path,term,(out.flags[0],),{'p':p,'k':k,'M':B.mod,'Q':'sum of two free Boolean input bits'})
 open(path+'.ring.json','w').write(json.dumps({'modulus':B.mod,'dag':B.d,'proof':B.p,'terminal':t,'used':sorted(deps_closure(B.p,t))},separators=(',',':')))
 for j in range(k):assert w**k*p**j%B.mod!=0
 print('nonvacuous power',p,k,'primitive used',used,'ER records',len(E.rec),'bytes',size,'stats',dict(E.stats),'Q=1 lower-exponent failures',k,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
