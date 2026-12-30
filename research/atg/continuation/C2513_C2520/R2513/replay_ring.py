"""Read/check detached explicit primitive RingDag proof JSON and emit ER.
Boolean inputs form initial prefix; modulus explicitly bounded by caller.
"""
import sys,json,itertools
from ring_to_er import Builder,Compiler,ER,ring,refs,ev,R,C,A,M,S,writeproof,deps_closure

def tu(x):return tuple(map(tu,x)) if isinstance(x,list) else x
def form(e,n):
 assert isinstance(e,tuple)
 if e[0]=='r':assert len(e)==2 and type(e[1])==int and 0<=e[1]<n
 elif e[0]=='c':assert len(e)==2 and type(e[1])==int
 else:assert e[0] in ('a','m','s') and len(e)==3;form(e[1],n);form(e[2],n)
def load(path,paid_modulus):
 x=json.load(open(path));mod=x['modulus'];assert type(mod)==int and 1<mod<=paid_modulus
 d=[tu(e) if e is not None else None for e in x['dag']];n=0
 while n<len(d) and d[n] is None:n+=1
 assert n>=1 and all(e is not None for e in d[n:])
 for j in range(n,len(d)):form(d[j],j)
 b=Builder(n,mod);b.d=d
 for i,line in enumerate(x['proof']):
  tag,args,eq=tu(line);l,r=eq;form(l,len(d));form(r,len(d))
  def get(j):assert type(j)==int and 0<=j<i;return b.p[j][2]
  if tag=='ring':name,ts=args;assert eq==ring(name,ts)
  elif tag=='refl':q,=args;assert eq==(q,q)
  elif tag=='defn':j,=args;assert type(j)==int and n<=j<len(d) and eq==(R(j),d[j])
  elif tag=='lit':a,c=args;assert type(a)==int and type(c)==int and (a-c)%mod==0 and eq==(C(a),C(c))
  elif tag=='local':ids,ll,rr=args;assert eq==(ll,rr) and len(ids)<=12 and all(type(j)==int and 0<=j<n for j in ids) and refs(l)|refs(r)<=set(ids)
  elif tag=='sym':j,=args;assert eq==get(j)[::-1]
  elif tag=='trans':j,k=args;a,m=get(j);mm,c=get(k);assert m==mm and eq==(a,c)
  elif tag=='cong':op,j,k=args;a,c=get(j);aa,cc=get(k);f={'a':A,'m':M,'s':S}[op];assert eq==(f(a,aa),f(c,cc))
  else:raise AssertionError(tag)
  if tag=='local':
   for bits in itertools.product((0,1),repeat=len(ids)):
    env=dict(zip(ids,bits));assert (ev(l,env)-ev(r,env))%mod==0
  b.p.append((tag,args,eq))
 t=x['terminal'];assert type(t)==int and 0<=t<len(b.p)
 return b,t

def run(path,paid,out):
 b,t=load(path,paid);er=ER([],b.n);comp=Compiler(b,er);l,used=comp.compile(t);r=comp.expr(b.p[t][2][1]);assert b.p[t][2][1]==C(0),'fixture terminal zero equation; generic compiler supports paired bit equivalences'
 term=er.rup((l.flags[0],));size=writeproof(er,out,term,(l.flags[0],),{'modulus':b.mod,'source':path,'used':used})
 print('DETACHED RING CHECK',path,'all source lines',len(b.p),'terminal dependency lines',used,'ER records',len(er.rec),'bytes',size)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
