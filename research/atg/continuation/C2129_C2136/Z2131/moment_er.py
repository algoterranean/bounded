from pathlib import Path
import sys,contextlib,io,importlib.util
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2113_C2120/Z2115'))
from affine_er import *
p=base/'C2121_C2128/A2125/check.py';spec=importlib.util.spec_from_file_location('a2125',p);M=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(M)
Z=frozenset();ONE=frozenset({0})
def add(P,Q):return P^Q
def mul(P,Q):
 out=set()
 for a in P:
  for b in Q:
   c=a|b
   if c in out:out.remove(c)
   else:out.add(c)
 return frozenset(out)
def mon(m):return frozenset({m})
def lin(v):return frozenset(1<<j for j in M.bits(v))
def and_clauses(a,b,c):return {frozenset((-a,-b,c)),frozenset((a,-c)),frozenset((b,-c))}
class Algebra:
 def __init__(self,n,C,Araw=None):
  self.A=ER(n,C) if Araw is None else Araw;self.P=self.A.P;self.n=n;self.zero=self.A.form(0)
  self.one=self.fresh({frozenset((1,))},unit=True)
  self.mono={0:self.one,**{1<<i:i+1 for i in range(n)}}
  self.pol={Z:self.zero,ONE:self.one};self.ag={};self.xg={};self.mp={};self.pr={};self.xr={};self.defs={}
 def check_defs(self,exhaustive=False):
  records={}
  for mask,(v,a,b,C) in self.A.gates.items():
   records[v]=('a0' if not mask else 'x',a,b,C)
  records[self.one]=('a1',0,0,{frozenset((self.one,))})
  for op,tab in [('a',self.ag),('x',self.xg)]:
   for (a,b),v in tab.items():
    assert v not in records
    records[v]=(op,a,b,and_clauses(a,b,v) if op=='a' else xor_clauses(a,b,v))
  assert sorted(records)==list(range(self.n+1,self.A.next))
  ds=[]
  for v,(op,a,b,C) in sorted(records.items()):
   assert op in ('a0','a1') or 0<a<v and 0<b<v
   ds+=sorted(C,key=lambda c:tuple(sorted(c)))
  assert ds==self.A.defs and ds[:self.A.initial_defs]==self.P.base[:self.A.initial_defs]
  assert ds[self.A.initial_defs:]==self.P.defs
  if exhaustive:
   for x in range(1<<self.n):
    a={j+1:(x>>j)&1 for j in range(self.n)}
    for v,(op,u,w,C) in sorted(records.items()):
     a[v]=0 if op=='a0' else 1 if op=='a1' else (a[u]&a[w] if op=='a' else a[u]^a[w])
     assert all(any(a[abs(l)]==int(l>0) for l in c) for c in C)
    for p,v in self.pol.items():assert a[v]==(sum((x&m)==m for m in p)&1)
  return len(records)
 def fresh(self,C,unit=False):
  v=self.A.next;self.A.next+=1
  if unit:C={frozenset((v,))}
  self.A.add_defs(C);return v
 def refs(self,v):
  return self.defs.get(v,[])
 def gate(self,a,b,op):
  k=tuple(sorted((a,b)));tab=self.ag if op=='a' else self.xg
  if k in tab:return tab[k]
  v=self.A.next
  C=and_clauses(a,b,v) if op=='a' else xor_clauses(a,b,v)
  z=self.fresh(C);tab[k]=z;self.defs[z]=[self.P.index[c] for c in C if not taut(c)]
  return z
 def M(self,m):
  if m in self.mono:return self.mono[m]
  h=1<<(m.bit_length()-1);v=self.gate(self.M(m^h),self.M(h),'a');self.mono[m]=v;return v
 def Pid(self,p):
  if p in self.pol:return self.pol[p]
  if all(m and m&(m-1)==0 for m in p):
   v=self.A.form(xsum(p));self.pol[p]=v
   return v
  if len(p)==1:v=self.M(next(iter(p)))
  else:
   m=max(p);v=self.gate(self.Pid(p-mon(m)),self.M(m),'x')
  self.pol[p]=v;return v
 def pre(self,p):
  v=self.Pid(p)
  if len(p)>1 and all(m and m&(m-1)==0 for m in p):return self.A.refs(xsum(p))
  return self.refs(v) if len(p)>1 else []
 def eq(self,a,b,G,refs):
  if a==b:return []
  return [self.A.entail(refs,G|frozenset(c)) for c in [(-a,b),(a,-b)] if not taut(G|frozenset(c))]
 def req(self,G,lit,refs):
  g=G|{lit}
  return None if taut(g) else self.A.entail(refs,g)
 def xorrel(self,p,q):
  k=(p,q)
  if k in self.xr:return self.xr[k]
  z=p^q;a,b,c=map(self.Pid,(p,q,z));refs=self.A.refs(0)
  if p and q and z:
   m=max(p|q);pp=p-mon(m);qq=q-mon(m)
   refs+=self.xorrel(pp,qq)
   for w in (p,q,z):
    if m in w:refs+=self.pre(w)
  rr=[self.A.entail(refs,d) for d in xor_clauses(a,b,c) if not taut(d)]
  self.xr[k]=rr;return rr
 def monprod(self,a,b):
  k=(a,b)
  if k in self.mp:return self.mp[k]
  x,y,z=map(self.M,(a,b,a|b));w=self.gate(x,y,'a')
  if not a or not b:
   refs=[self.P.index[frozenset((self.one,))]]+self.refs(w)
  elif a==b:refs=self.refs(w)
  else:
   h=1<<((a|b).bit_length()-1);aa=a&~h;bb=b&~h
   ca,cb=self.M(aa),self.M(bb);cc=self.M(aa|bb)
   sub=self.gate(ca,cb,'a');refs=self.monprod(aa,bb)+self.refs(sub)+self.refs(w)
   for k0 in (a,b,a|b):
    if k0&h and k0!=h:refs+=self.refs(self.M(k0))
   # When a or b is exactly h, its shorter monomial is constant true.
   refs+=[self.P.index[frozenset((self.one,))]]
  rr=self.eq(w,z,Z,refs);self.mp[k]=rr;return rr
 def prod(self,p,q):
  k=(p,q);z=mul(p,q)
  if k in self.pr:return z,self.pr[k]
  x,y,c=map(self.Pid,(p,q,z));w=self.gate(x,y,'a')
  if not p or not q:refs=self.A.refs(0)+self.refs(w)
  elif len(p)==len(q)==1:refs=self.monprod(next(iter(p)),next(iter(q)))
  elif len(p)>1:
   m=max(p);a=p-mon(m);b=mon(m);u,ru=self.prod(a,q);v,rv=self.prod(b,q)
   wa=self.gate(self.Pid(a),y,'a');wb=self.gate(self.Pid(b),y,'a')
   refs=ru+rv+self.refs(wa)+self.refs(wb)+self.refs(w)+self.pre(p)+self.xorrel(u,v)
  else:
   u,rr=self.prod(q,p);assert u==z
   self.pr[k]=rr;return z,rr
  rr=self.eq(w,c,Z,refs);self.pr[k]=rr;return z,rr
 def g(self,E):return frozenset(-lit(self.A.form(v),b) for v,b in E)
 def subs(self,E,p):
  # Return proof that p=0 conditional on consistent affine E, provided
  # polynomial obtained by exact Gaussian parametrization is zero.
  G=self.g(E);assert not taut(G) and consistent(E)
  piv={v.bit_length()-1 for v in basis(v for v,b in E)}
  free=[i for i in range(self.n) if i not in piv]
  b=solution(E);assert b is not None
  zero=[(v,0) for v,_ in E]
  dirs=[solution(zero+[(1<<i,int(i==j)) for i in free]) for j in free]
  S=[];EQ=[]
  for i in range(self.n):
   L=sum(1<<j for j,u in zip(free,dirs) if (u>>i)&1);c=(b>>i)&1
   Q=lin(L)^(ONE if c else Z);x=i+1;y=self.Pid(Q)
   rr=[]
   if x!=y:
    a=self.A.form(L)
    for val in (0,1):
     F=E+[(1<<i,val),(L,val^c^1)]
     if not taut(self.g(F)):rr.append(self.A.dead_guard(F))
    rr=[r for r in rr if r is not None]
    if c:rr+=self.xorrel(lin(L),ONE)
    rr+= [self.P.index[frozenset((self.one,))]]
    rr=self.eq(x,y,G,rr)
   S.append(Q);EQ.append(rr)
  mon_cache={0:(ONE,[])}
  def submon(m):
   if m in mon_cache:return mon_cache[m]
   h=1<<(m.bit_length()-1);j=h.bit_length()-1
   if m==h:ans=(S[j],EQ[j])
   else:
    q,rr=submon(m^h);z,rz=self.prod(q,S[j])
    a=self.M(m);w=self.gate(self.Pid(q),self.Pid(S[j]),'a')
    ans=(z,self.eq(a,self.Pid(z),G,rr+EQ[j]+rz+self.refs(w)+self.refs(a)))
   mon_cache[m]=ans;return ans
  def subpoly(p):
   if not p:return Z,[]
   if len(p)==1:return submon(next(iter(p)))
   m=max(p);a=p-mon(m);q,rq=subpoly(a);v,rv=submon(m);z=q^v
   return z,self.eq(self.Pid(p),self.Pid(z),G,rq+rv+self.pre(p)+self.xorrel(q,v))
  q,rr=subpoly(p);assert not q
  return self.req(G,-self.Pid(p),rr+self.A.refs(0))
 def poly(self,V,Mons,p):
  out=Z
  for j in M.bits(p):
   t=ONE
   for k in M.bits(Mons[j]):t=mul(t,lin(V[k]))
   out^=t
  return out
 def transfer(self,E,F,p,r):
  G=self.g(E);T=G|{-self.Pid(p)}
  if taut(T):return None
  if r is None:
   # F's blocker is tautological only if F inconsistent syntactically
   # or polynomial equals a fixed true guard atom; latter forces T taut
   # or use direct guarded entailment below via an actual forced eq.
   refs=[]
  else:refs=[r]
  for v,b in F:
   g=self.g(E+[(v,1-b)])
   if taut(g):continue
   if not consistent(E+[(v,1-b)]):refs.append(self.A.dead_guard(E+[(v,1-b)]))
   else:raise AssertionError('nonentailed guard')
  # Eliminate extra guard literals incrementally, keeping at most one
  # affine contradiction proof per resolution step.
  if r is None:
   # taut-blocker means F fixes p=0 syntactically; use forced equation.
   rr=next((k for k in refs if self.P.lines[k]<=T),None);assert rr is not None
   return weak(self.P,rr,T)
  row=weak(self.P,r,self.P.lines[r]|T)
  for k in refs[1:]:
   extra=self.P.lines[k]-G
   if not extra: return weak(self.P,k,T)
   if len(extra)==1:
    l=next(iter(extra))
    if -l in self.P.lines[row] and -l not in T:row=resolve(self.P,row,k,-l)
  return weak(self.P,row,T)
 def merge_clause(self,T,clause,branch):
  if taut(T):return None
  row=weak(self.P,self.P.index[clause],clause|T)
  for l in sorted(clause):
   if l in T or l not in self.P.lines[row]:continue
   r=branch(l)
   assert r is not None,(l,T)
   if self.P.lines[r]<=T:return weak(self.P,r,T)
   row=resolve(self.P,row,r,l)
  return weak(self.P,row,T)
 def local(self,E,p,Ci):
  T=self.g(E)|{-self.Pid(p)}
  if taut(T):return None
  if not consistent(E):return weak(self.P,self.A.dead_guard(E),T)
  inv={-lit(self.A.form(v),1-b):(v,b) for v,b in Ci}
  def branch(l):
   F=E+[inv[l]]
   if not consistent(F):
    r=self.A.dead_guard(F);assert r is not None
    return weak(self.P,r,T|{-l})
   return self.subs(F,p)
  return self.merge_clause(T,frozenset(inv),branch)
 def zero_prod(self,p,q,G,r,left=True):
  z,rr=self.prod(p,q);w=self.gate(self.Pid(p),self.Pid(q),'a')
  return z,self.req(G,-self.Pid(z),([r] if r is not None else [])+rr+self.refs(w))
 def zero_sum(self,p,q,G,r,s):
  refs=[k for k in (r,s) if k is not None]+self.xorrel(p,q)
  return self.req(G,-self.Pid(p^q),refs)
 def sum_zero(self,terms,G):
  p=Z;r=weak(self.P,self.A.refs(0)[0],G|{-self.zero}) if not taut(G|{-self.zero}) else None
  for q,s in terms:
   r=self.zero_sum(p,q,G,r,s);p^=q
  return p,r
 def split(self,E,J,p,branch):
  T=self.g(E)|{-self.Pid(p)}
  if taut(T):return None
  if not consistent(E):return weak(self.P,self.A.dead_guard(E),T)
  if not J:return branch(E)
  v=J[0];x=self.A.form(v)
  a=self.split(E+[(v,0)],J[1:],p,branch)
  b=self.split(E+[(v,1)],J[1:],p,branch)
  if a is None:return weak(self.P,b,T)
  if b is None:return weak(self.P,a,T)
  return weak(self.P,resolve(self.P,a,b,x),T)

def solve_moment(n,C,t,cap=8,Araw=None):
 A=Algebra(n,C,Araw);P=A.P
 if not C:return 'unknown',A,None,{}
 U,T,adj,starts,rows,R,extra,local,H=M.B.structure(C)
 d=len(extra);h=max(map(len,H));mm=M.monomials(d,t);D=len(mm)
 st={'h':h,'defect':d,'D':D,'merges':0}
 if h>cap:return 'unknown',A,None,st
 def eqs(V,a):return [(v,(a>>j)&1) for j,v in enumerate(V)]
 def polys(V,ann):return [A.poly(V,mm,p) for p in ann]
 def run(i,par,E):
  children=[(W,run(j,i,W)) for j,W in adj[i] if j!=par]
  S0=local[i];all_alpha={}
  for a in range(1<<len(H[i])):
   V=list(S0);F=eqs(H[i],a);G=A.g(F)
   S=basis(v for l in C[i] for v in M.span_aff(M.affine(F+[l],V,n),mm,t))
   ann=M.ann(S,D);pp=polys(V,ann)
   pr=[A.local(F,p,C[i]) for p in pp]
   for W,(CV,CT) in children:
    key=sum(M.parity(M.B.coeff(H[i],v)&a)<<j for j,v in enumerate(W))
    Q,qa,qp,qr=CT[key];nv=[v^w for v,w in zip(V,CV)]
    new=basis(M.addphi(u,v,mm) for u in S for v in Q)
    na=M.ann(new,D);np=polys(nv,na);nr=[]
    gs=[M.tensor(u,1<<j,D) for u in ann for j in range(D)]+[M.tensor(1<<j,v,D) for v in qa for j in range(D)]
    dims=[A.poly(V,mm,1<<j) for j in range(D)];cdims=[A.poly(CV,mm,1<<j) for j in range(D)]
    cr=[A.transfer(F,eqs(W,key),p,r) for p,r in zip(qp,qr)]
    for j,(a0,p) in enumerate(zip(na,np)):
     if taut(G|{-A.Pid(p)}):nr.append(None);continue
     co=coeff([(v,0) for v in gs],(M.mat(a0,mm),0));assert co is not None
     terms=[]
     for k in M.bits(co):
      if k<len(ann)*D:
       u,v=divmod(k,D);terms.append(A.zero_prod(pp[u],cdims[v],G,pr[u]))
      else:
       u,v=divmod(k-len(ann)*D,D);terms.append(A.zero_prod(dims[v],qp[u],G,cr[u],False))
     q,r=A.sum_zero(terms,G);assert q==p
     nr.append(r)
    V,S,ann,pp,pr=nv,new,na,np,nr;st['merges']+=1
   all_alpha[a]=(V,S,ann,pp,pr)
  V=next(iter(all_alpha.values()))[0]
  groups={}
  for a in all_alpha:
   key=sum(M.parity(M.B.coeff(H[i],v)&a)<<j for j,v in enumerate(E))
   groups.setdefault(key,[]).append(a)
  J=list(E)
  for v in H[i]:
   if len(basis(J+[v]))>len(J):J.append(v)
  out={}
  for key,alphas in groups.items():
   F=eqs(E,key);S=basis(v for a in alphas for v in all_alpha[a][1]);ann=M.ann(S,D);pp=polys(V,ann);pr=[]
   for u,p in zip(ann,pp):
    def branch(K):
     a0=sum(M.parity(M.B.coeff(J,v)&sum(b<<j for j,w in enumerate(J) for v0,b in K if v0==w))<<k for k,v in enumerate(H[i]))
     _,_,aa,ap,ar=all_alpha[a0];co=M.B.coeff(aa,u);assert co is not None
     G=A.g(K);terms=[]
     for j in M.bits(co):terms.append((ap[j],A.transfer(K,eqs(H[i],a0),ap[j],ar[j])))
     q,r=A.sum_zero(terms,G);assert q==p;return r
    pr.append(A.split(F,J[len(E):],p,branch))
   out[key]=(S,ann,pp,pr)
  return V,out
 V,T=run(0,-1,());assert not any(V)
 S,ann,pp,pr=T[0]
 co=M.B.solve([(v,0) for v in S]+[(M.phi(0,mm),1)])
 A.check_defs()
 if co is None:return 'unknown',A,None,st
 # ann contains a polynomial evaluating 1, root zero mask means it is constant 1.
 idx=next(j for j,p in enumerate(pp) if p==ONE)
 r=resolve(P,pr[idx],P.index[frozenset((A.one,))],-A.one)
 assert not P.lines[r] and P.checked([frozenset()],[r])
 return 'no',A,r,st
