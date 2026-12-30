"""Primitive no-guard integral charge identity -> powered weighted receipt.
Reuses R2513 ring proof builder and paid numeric ER compiler.
"""
import sys,pathlib,itertools,json,time
PREV=pathlib.Path(__file__).resolve().parents[2]/'C2513_C2520'/'R2513'
sys.path.insert(0,str(PREV))
from ring_to_er import *
from power_lemma import shuffle

def rf(op,xs):
 assert xs
 if len(xs)==1:return xs[0]
 return op(xs[0],rf(op,xs[1:]))
def opfn(op):return A if op=='a' else M
def assoc(op):return 'aa' if op=='a' else 'ma'
def comm(op):return 'ac' if op=='a' else 'mc'
def flat(op,e):return flat(op,e[1])+flat(op,e[2]) if e[0]==op else [e]
def join(b,op,xs,ys):
 f=opfn(op);a=rf(f,xs);c=rf(f,ys)
 if len(xs)==1:return b.refl(f(a,c))
 x=xs[0];rest=rf(f,xs[1:]);h=join(b,op,xs[1:],ys)
 return b.chain(b.ax(assoc(op),x,rest,c),b.R(op,x,h))
def flatten(b,op,e):
 if e[0]!=op:return [e],b.refl(e)
 xs,h1=flatten(b,op,e[1]);ys,h2=flatten(b,op,e[2]);return xs+ys,b.chain(b.cong(op,h1,h2),join(b,op,xs,ys))
def swapat(b,op,xs,j):
 f=opfn(op)
 if j:
  h=swapat(b,op,xs[1:],j-1);return b.R(op,xs[0],h)
 a,c=xs[:2]
 if len(xs)==2:return b.ax(comm(op),a,c)
 t=rf(f,xs[2:]);return b.chain(b.sym(b.ax(assoc(op),a,c,t)),b.L(op,b.ax(comm(op),a,c),t),b.ax(assoc(op),c,a,t))
def acnorm(b,op,e):
 xs,h=flatten(b,op,e)
 for i in range(1,len(xs)):
  j=i
  while j>0 and repr(xs[j-1])>repr(xs[j]):
   h=b.trans(h,swapat(b,op,xs,j-1));xs[j-1],xs[j]=xs[j],xs[j-1];j-=1
 return h

def ac(b,op,a,c):
 if a==c:return b.refl(a)
 h1=acnorm(b,op,a);h2=acnorm(b,op,c);assert b.get(h1)[1]==b.get(h2)[1],(a,c,b.get(h1),b.get(h2));return b.trans(h1,b.sym(h2))
def conglist(b,op,hs):
 if len(hs)==1:return hs[0]
 return b.cong(op,hs[0],conglist(b,op,hs[1:]))
def distlist(b,w,ts):
 if len(ts)==1:return b.refl(M(w,ts[0]))
 return b.chain(b.ax('dist',w,ts[0],rf(A,ts[1:])),b.R('a',M(w,ts[0]),distlist(b,w,ts[1:])))
def expand(b,e,allowed=None):
 if e[0]=='r' and b.d[e[1]] is not None and (allowed is None or e[1] in allowed):
  return b.trans(b.defn(e),expand(b,b.d[e[1]],allowed))
 if e[0] in ('a','m','s'):return b.cong(e[0],expand(b,e[1],allowed),expand(b,e[2],allowed))
 return b.refl(e)

def prod(xs):return rf(M,xs) if xs else one
def sumx(xs):return rf(A,xs) if xs else zero

def graph(n):
 assert n>=3
 return sorted({tuple(sorted((v,(v+1)%n))) for v in range(n)}|({(v,v+n//2) for v in range(n//2)} if n%2==0 and n>=4 else set()))

def row_data(b,n,p,offset,own):
 E=graph(n);width=1 if p==2 else 2;bits={e:tuple(offset+width*j+t for t in range(width)) for j,e in enumerate(E)}
 # Numeric symbol definitions, actual bit decode.
 Z={e:b.adddef(sumx([M(C(2**j),R(x)) for j,x in enumerate(bits[e])])) for e in E}
 P=[];Q=[];L=[];localp=[];idemp=[];clauses=[];vertex_bits=[]
 for v in range(n):
  inc=[(e,1 if e[0]==v else -1) for e in E if v in e];ids=[x for e,_ in inc for x in bits[e]];c=int(v==0);bad=[];qs=[]
  for pat in itertools.product((0,1),repeat=len(ids)):
   env=dict(zip(ids,pat));zs={e:sum(2**j*env[x] for j,x in enumerate(bits[e])) for e,_ in inc};lin=sum(sign*zs[e] for e,sign in inc)-c
   if all(z<p for z in zs.values()) and lin%p==0:
    if lin:qs.append(M(C(lin//p),prod([R(x) if env[x] else S(one,R(x)) for x in ids])))
   else:
    bad.append(S(one,prod([R(x) if env[x] else S(one,R(x)) for x in ids])))
    clauses.append(tuple(-(x+1) if env[x] else x+1 for x in ids))
  pv=b.adddef(prod(bad));P.append(pv);vertex_bits.append(ids)
  if not own:continue
  qv=b.adddef(sumx(qs));lv=b.adddef(sumx([Z[e] if sign==1 else M(neg,Z[e]) for e,sign in inc]+[C(-c)]));Q.append(qv);L.append(lv)
  # Exact local identity checked on constant incident Boolean tuple, never global assignments.
  lhs=M(pv,lv);rhs=M(C(p),M(pv,qv));a=expand(b,lhs);d=expand(b,rhs)
  loc=b.local(ids,b.get(a)[1],b.get(d)[1]);hp=b.chain(a,loc,b.sym(d));localp.append(hp)
  a=expand(b,M(pv,pv));d=expand(b,pv);idem=b.local(ids,b.get(a)[1],b.get(d)[1]);idemp.append(b.chain(a,idem,b.sym(d)))
 V=b.adddef(prod(P));meta={'edges':E,'bits':bits,'clauses':clauses,'P':P,'V':V,'vertex_bits':vertex_bits}
 if not own:return V,None,None,meta
 VP=prod(P);dV=b.defn(V);terms=[]
 # Lift every local identity into the whole row validity context.
 for i in range(n):
  W=prod(P[:i]+P[i+1:]);lhs=M(V,L[i]);mid=M(VP,L[i]);targ=M(W,M(P[i],L[i]));right=M(W,M(C(p),M(P[i],Q[i])));rr=M(M(C(p),VP),Q[i]);h=b.chain(b.L('m',dV,L[i]),ac(b,'m',mid,targ),b.R('m',W,localp[i]),ac(b,'m',right,rr),b.L('m',b.R('m',C(p),b.sym(dV)),Q[i]));terms.append(h)
 # V*sum L = p*V*sum Q, all terms explicit.
 total=b.chain(distlist(b,V,L),conglist(b,'a',terms),b.sym(distlist(b,M(C(p),V),Q)))
 # Expand ONLY L definitions, retain Z named atoms. Orient exact cancellation.
 expr=sumx(L);exp=expand(b,expr,{x[1] for x in L});expanded=b.get(exp)[1]
 paired=[A(Z[e],M(neg,Z[e])) for e in E];consts=[C(-int(v==0)) for v in range(n)];target=sumx(paired+consts)
 cancel=b.chain(exp,ac(b,'a',expanded,target),conglist(b,'a',[b.ax('an',Z[e]) for e in E]+[b.refl(c) for c in consts]),b.local([],sumx([zero]*len(E)+consts),neg))
 # V*(-1) = p*V*sum Q -> V = p*Qglobal
 h=b.chain(b.R('m',V,b.sym(cancel)),total)
 H=M(neg,M(V,sumx(Q)));Qglobal=b.adddef(H)
 left=M(neg,M(V,neg));lre=M(M(neg,neg),V)
 lhs_eq=b.chain(ac(b,'m',left,lre),b.L('m',b.local([],M(neg,neg),one),V),b.ax('mc',one,V),b.ax('mo',V))
 right=M(neg,M(M(C(p),V),sumx(Q)));rre=M(C(p),H)
 div=b.chain(b.sym(lhs_eq),b.R('m',neg,h),ac(b,'m',right,rre),b.R('m',C(p),b.sym(b.defn(Qglobal))))
 assert b.get(div)==(V,M(C(p),Qglobal))
 # V^2 = V by actual local clause-conjunction idempotence, not by unsat.
 sq=b.chain(b.cong('m',dV,dV),ac(b,'m',M(VP,VP),prod([M(x,x) for x in P])),conglist(b,'m',idemp),b.sym(dV));assert b.get(sq)==(M(V,V),V)
 return V,(div,Qglobal),sq,meta

def kpower(b,V,idemp,div,Q,p,k):
 # Derive V=V^k=(pQ)^k=p^k Q^k without ever a V=0 source line.
 h=b.chain(b.ax('mc',one,V),b.ax('mo',V));pv=M(one,V)
 for _ in range(1,k):h=b.chain(b.L('m',h,V),idemp);pv=M(pv,V)
 hcon=b.refl(one)
 for _ in range(k):hcon=b.cong('m',hcon,div)
 pq=M(C(p),Q);powpq=one;powq=one;fact=b.sym(b.ax('mo',one))
 for j in range(k):
  qnew=M(powq,Q);fact=b.chain(b.L('m',fact,pq),shuffle(b,C(p**j),powq,C(p),Q),b.L('m',b.local([],M(C(p**j),C(p)),C(p**(j+1))),qnew));powpq=M(powpq,pq);powq=qnew
 assert b.get(fact)==(power(pq,k),M(C(p**k),power(Q,k)))
 return b.chain(b.sym(h),hcon,fact)

def build(n,p,k,a=1):
 e=len(graph(n));off=1 if p==2 else 1+e;B=Builder(1+3*e,p**((a+1)*k));s=R(0)
 # Both actual rows plus selector; only own row has proof of divisibility.
 v2,d2,i2,meta2=row_data(B,n,2,1,p==2);v3,d3,i3,meta3=row_data(B,n,3,1+e,p==3)
 own=0 if p==2 else 1;vs=[v2,v3];div,Q=(d2 if p==2 else d3);idem=i2 if p==2 else i3
 pw=kpower(B,vs[own],idem,div,Q,p,k)
 masks=[S(one,s),s];weights=[3*6**a,2*6**a];omega=A(M(masks[0],C(weights[0])),M(masks[1],C(weights[1])));om=power(omega,k);terms=[M(masks[i],vs[i]) for i in range(2)];st=M(A(*terms),om)
 start=B.chain(B.ax('mc',A(*terms),om),B.ax('dist',om,*terms));proofs=[]
 for i in range(2):
  local=B.local([0],M(masks[i],om),M(masks[i],C(weights[i]**k)))
  h=B.chain(B.sym(B.ax('ma',om,masks[i],vs[i])),B.L('m',B.ax('mc',om,masks[i]),vs[i]),B.L('m',local,vs[i]))
  if i==own:
   W=C(weights[i]**k);pk=C(p**k);qk=power(Q,k)
   h=B.chain(h,B.R('m',M(masks[i],W),pw),ac(B,'m',M(M(masks[i],W),M(pk,qk)),M(M(W,pk),M(masks[i],qk))),B.L('m',B.local([],M(W,pk),zero),M(masks[i],qk)),B.ax('mc',zero,M(masks[i],qk)),B.ax('mz',M(masks[i],qk)))
  else:
   h=B.chain(h,B.L('m',B.R('m',masks[i],B.lit(weights[i]**k,0)),vs[i]),B.L('m',B.ax('mz',masks[i]),vs[i]),B.ax('mc',zero,vs[i]),B.ax('mz',vs[i]))
  proofs.append(h)
 t=B.chain(start,B.cong('a',*proofs),B.ax('az',zero));assert B.get(t)==(st,zero)
 # No submitted V=0 at either row before terminal; actual weight powers require precision.
 assert all(eq!=(v2,zero) and eq!=(v3,zero) for _,_,eq in B.p)
 return B,t,vs,meta2,meta3,(div,pw)

def run(n,p,k,path,compile_er=True,a=1):
 B,t,vs,m2,m3,key=build(n,p,k,a);used=deps_closure(B.p,t);assert all(i in used for i in key)
 cert={'modulus':B.mod,'dag':B.d,'proof':B.p,'terminal':t,'used':sorted(used),'power_dependencies':key,'row_refs':vs,'actual_cnf':[[1,*c] for c in m2['clauses']]+[[-1,*c] for c in m3['clauses']]}
 open(path+'.ring.json','w').write(json.dumps(cert,separators=(',',':')))
 print('PRIMITIVE source',n,p,k,'all',len(B.p),'used',len(used),'DAG nodes',len(B.d),'CNF clauses',len(cert['actual_cnf']),'power deps',key,flush=True)
 if compile_er:
  # Detached verified translator may be slow; source already exact.
  er=ER([],B.n);c=Compiler(B,er);out,_=c.compile(t);term=er.rup((out.flags[0],));size=writeproof(er,path,term,(out.flags[0],),{'p':p,'k':k,'n':n,'no_input_premises':True,'source_used':len(used)})
  print('ER',p,'records',len(er.rec),'bytes',size,dict(er.stats),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],'noer' not in sys.argv[5:],0 if 'low' in sys.argv[5:] else 1)
