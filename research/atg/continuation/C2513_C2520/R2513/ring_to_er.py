"""Primitive RingDag proof checker + paid numerical modulus ER translator.
Identity proofs generated with no source CNF assumptions. Reuses R2505 circuit/proof machinery.
"""
import json,sys,pathlib,itertools,time
REC=pathlib.Path(__file__).resolve().parents[2]/'recovery_20261230'/'R'
sys.path.insert(0,str(REC))
from er_charge import ER,Arith
R=lambda i:('r',i)
C=lambda n:('c',n)
A=lambda x,y:('a',x,y)
M=lambda x,y:('m',x,y)
S=lambda x,y:('s',x,y)
one=C(1);zero=C(0);neg=C(-1)
def power(x,k):
 t=one
 for _ in range(k):t=M(t,x)
 return t
def refs(e):return {e[1]} if e[0]=='r' else set() if e[0]=='c' else refs(e[1])|refs(e[2])
def ev(e,v):
 if e[0]=='r':return v[e[1]]
 if e[0]=='c':return e[1]
 a,b=ev(e[1],v),ev(e[2],v)
 return a+b if e[0]=='a' else a*b if e[0]=='m' else a-b

def ring(name,x):
 if name=='aa':a,b,c=x;return A(A(a,b),c),A(a,A(b,c))
 if name=='ma':a,b,c=x;return M(M(a,b),c),M(a,M(b,c))
 if name=='ac':a,b=x;return A(a,b),A(b,a)
 if name=='mc':a,b=x;return M(a,b),M(b,a)
 if name=='dist':a,b,c=x;return M(a,A(b,c)),A(M(a,b),M(a,c))
 if name=='az':a,=x;return A(a,zero),a
 if name=='mz':a,=x;return M(a,zero),zero
 if name=='mo':a,=x;return M(a,one),a
 if name=='ss':a,=x;return S(a,a),zero
 if name=='se':a,b=x;return S(a,b),A(a,M(neg,b))
 if name=='an':a,=x;return A(a,M(neg,a)),zero
 raise ValueError(name)

class Builder:
 def __init__(self,inputs,mod):self.n=inputs;self.d=[None]*inputs;self.p=[];self.mod=mod
 def adddef(self,e):assert all(i<len(self.d) for i in refs(e));i=len(self.d);self.d.append(e);return R(i)
 def emit(self,tag,args,eq):self.p.append((tag,args,eq));return len(self.p)-1
 def get(self,i):return self.p[i][2]
 def ax(self,name,*x):return self.emit('ring',(name,x),ring(name,x))
 def refl(self,x):return self.emit('refl',(x,),(x,x))
 def defn(self,x):return self.emit('defn',(x[1],),(x,self.d[x[1]]))
 def local(self,vs,l,r):
  assert len(vs)<=12 and refs(l)|refs(r)<=set(vs) and all(self.d[i] is None for i in vs)
  for bits in itertools.product((0,1),repeat=len(vs)):
   env=dict(zip(vs,bits));assert (ev(l,env)-ev(r,env))%self.mod==0,(l,r,env)
  return self.emit('local',(tuple(vs),l,r),(l,r))
 def lit(self,a,b):assert (a-b)%self.mod==0;return self.emit('lit',(a,b),(C(a),C(b)))
 def sym(self,i):l,r=self.get(i);return self.emit('sym',(i,),(r,l))
 def trans(self,i,j):l,m=self.get(i);m2,r=self.get(j);assert m==m2,(m,m2);return self.emit('trans',(i,j),(l,r))
 def chain(self,*inds):
  t=inds[0]
  for j in inds[1:]:t=self.trans(t,j)
  return t
 def cong(self,op,i,j):
  l,r=self.get(i);l2,r2=self.get(j);f={'a':A,'m':M,'s':S}[op]
  return self.emit('cong',(op,i,j),(f(l,l2),f(r,r2)))
 def L(self,op,i,x):return self.cong(op,i,self.refl(x))
 def R(self,op,x,i):return self.cong(op,self.refl(x),i)

def make_dag(length1,length2,mod):
 n=1+(length1+1)+(length2+1);b=Builder(n,mod);s=R(0);rows=[];pfs=[]
 for tag,offset,length in [(2,1,length1),(3,2+length1,length2)]:
  xs=[R(offset+i) for i in range(length+1)];W=xs[0];ih=b.local([W[1]],M(W,W),W)
  for i in range(length):
   x,y=xs[i:i+2];P=S(one,M(x,S(one,y)));wp=b.adddef(M(W,P));d=b.defn(wp)
   h=b.local([x[1],y[1]],M(x,M(P,y)),M(x,P))
   # W' y = (W P)y = W(P y) = (W x)(P y)
   # = W(x(P y)) = W(x P) = (W x)P = W P = W'.
   ih=b.chain(b.L('m',d,y),b.ax('ma',W,P,y),b.L('m',b.sym(ih),M(P,y)),
      b.ax('ma',W,x,M(P,y)),b.R('m',W,h),b.sym(b.ax('ma',W,x,P)),
      b.L('m',ih,P),b.sym(d));W=wp
  x=xs[-1];V=b.adddef(M(W,S(one,x)));d=b.defn(V)
  # W(1-x)=W + W((-1)x)=W + (-1)(W x)= W + (-1)W=0.
  hinner=b.chain(b.sym(b.ax('ma',W,neg,x)),b.L('m',b.ax('mc',W,neg),x),b.ax('ma',neg,W,x),b.R('m',neg,ih))
  pf=b.chain(d,b.R('m',W,b.ax('se',one,x)),b.ax('dist',W,one,M(neg,x)),
     b.cong('a',b.ax('mo',W),hinner),b.ax('an',W))
  rows.append(V);pfs.append(pf)
 # keep all actual DAG nodes, but choose only the row's proof segment per place below.
 return b,s,rows,pfs

# For per-place proof, construct both rows with explicit DAG and one proof only;
# remove unused row's proof records and remap earlier references.
def deps_closure(proof,terminal):
 seen=set()
 def visit(i):
  if i in seen:return
  seen.add(i);tag,args,_=proof[i]
  if tag=='sym':visit(args[0])
  elif tag=='trans':visit(args[0]);visit(args[1])
  elif tag=='cong':visit(args[1]);visit(args[2])
 visit(terminal);return seen

def weight_proof(length1,length2,p,k):
 mod=p**(2*k);b,s,vs,pfs=make_dag(length1,length2,mod)
 # Only own row's original proof may be used in weighted identity.
 own=0 if p==2 else 1;mask=[S(one,s),s];weights=[18,12]
 omega=A(M(mask[0],C(18)),M(mask[1],C(12)));om=power(omega,k)
 terms=[M(mask[i],vs[i]) for i in range(2)]
 scalar=M(A(*terms),om)
 start=b.chain(b.ax('mc',A(*terms),om),b.ax('dist',om,*terms));termproof=[]
 for i in range(2):
  local=b.local([0],M(mask[i],om),M(mask[i],C(weights[i]**k)))
  h=b.chain(b.sym(b.ax('ma',om,mask[i],vs[i])),b.L('m',b.ax('mc',om,mask[i]),vs[i]),b.L('m',local,vs[i]))
  if i==own:
   h=b.chain(h,b.R('m',M(mask[i],C(weights[i]**k)),pfs[i]),b.ax('mz',M(mask[i],C(weights[i]**k))))
  else:
   h=b.chain(h,b.L('m',b.R('m',mask[i],b.lit(weights[i]**k,0)),vs[i]),b.L('m',b.ax('mz',mask[i]),vs[i]),b.ax('mc',zero,vs[i]),b.ax('mz',vs[i]))
  termproof.append(h)
 terminal=b.chain(start,b.cong('a',*termproof),b.ax('az',zero))
 assert b.get(terminal)==(scalar,zero)
 return b,terminal,own,vs,pfs

class Compiler:
 def __init__(self,b,er):
  self.b=b;self.er=er;self.A=Arith(er,b.mod,er.false);self.vals=[];self.cache={};self.hist=[]
  for i,d in enumerate(b.d):
   if d is None:
    bits=(i+1,)+tuple(er.false for _ in range(self.A.width-1));v=self.A.from_bits(bits,[0,1],(i+1,))
   else:v=self.expr(d)
   self.vals.append(v)
 def expr(self,e):
  if e in self.cache:return self.cache[e]
  if e[0]=='r':v=self.vals[e[1]]
  elif e[0]=='c':v=self.A.const(e[1])
  else:v=self.A.op(self.expr(e[1]),self.expr(e[2]),{'a':'add','m':'mul','s':'sub'}[e[0]])
  self.cache[e]=v;return v
 def compile(self,terminal):
  used=deps_closure(self.b.p,terminal);checked={}
  for i,(tag,args,eq) in enumerate(self.b.p):
   if i not in used:continue
   l,r=eq
   if tag=='ring':name,terms=args;assert eq==ring(name,terms);bases=[self.expr(x) for x in terms]
   elif tag=='refl':x,=args;assert eq==(x,x);bases=[]
   elif tag=='defn':j,=args;assert eq==(R(j),self.b.d[j]);bases=[]
   elif tag=='lit':a,b=args;assert (a-b)%self.b.mod==0 and eq==(C(a),C(b));bases=[]
   elif tag=='local':ids,ll,rr=args;assert eq==(ll,rr) and len(ids)<=12 and refs(l)|refs(r)<=set(ids) and all(self.b.d[j] is None for j in ids)
   # Independent source syntax/constant/local validation before propositional translation.
   if tag=='local':
    for bits in itertools.product((0,1),repeat=len(ids)):
     env=dict(zip(ids,bits));assert (ev(l,env)-ev(r,env))%self.b.mod==0
    bases=[self.vals[j] for j in ids]
   elif tag=='sym':j,=args;assert j in checked and eq==checked[j][::-1];bases=[]
   elif tag=='trans':j,k=args;assert j in checked and k in checked;u,v=checked[j];vv,w=checked[k];assert v==vv and eq==(u,w);bases=[]
   elif tag=='cong':op,j,k=args;assert j in checked and k in checked;u,v=checked[j];a,b=checked[k];f={'a':A,'m':M,'s':S}[op];assert eq==(f(u,a),f(v,b));bases=[self.expr(u),self.expr(a)]
   elif tag not in ('ring','refl','defn','lit'):raise AssertionError(tag)
   self.A.equiv(self.expr(l),self.expr(r),bases);checked[i]=eq
  return self.expr(self.b.p[terminal][2][0]),len(used)

def writeproof(er,path,term,target,meta):
 obj={'format':'ER-RUP-v1','n_input':er.input_n,'cnf':[list(c) for c in er.cnf],'proof':er.rec,'terminal':term,'target':list(target),**meta}
 raw=json.dumps(obj,separators=(',',':')).encode();open(path,'wb').write(raw)
 return len(raw)

def run(length1,length2,k,p,path):
 b,t,own,vs,pfs=weight_proof(length1,length2,p,k);er=ER([],b.n);comp=Compiler(b,er);scalar,used=comp.compile(t)
 assert 0 in scalar.flags
 terminal=er.rup((scalar.flags[0],));size=writeproof(er,path,terminal,(scalar.flags[0],),{'prime':p,'k':k,'modulus':b.mod,'lengths':[length1,length2]})
 # Exact source proof records in machine-readable format, independent of ER output.
 cert={'modulus':b.mod,'dag':b.d,'proof':b.p,'terminal':t,'used':sorted(deps_closure(b.p,t)),'own':own}
 open(path+'.ring.json','w').write(json.dumps(cert,separators=(',',':')))
 print('prime',p,'M',b.mod,'source used lines',used,'ER records',len(er.rec),'bytes',size,'stats',dict(er.stats),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5])
