"""Reconstructed R2505 ER/RUP producer. Source reconstructed from actual prior tool input; not byte-identical certified. No global assignment enumeration."""
import json,sys,time,itertools
from collections import defaultdict,deque
from dataclasses import dataclass

def canon(c):return tuple(sorted(set(c),key=lambda x:(abs(x),x)))
class ER:
 def __init__(self,cnf,nvars):
  self.n=nvars;self.input_n=nvars;self.cnf=[canon(c) for c in cnf];self.db=[];self.occ=defaultdict(list);self.units=[];self.idx={};self.rec=[];self.gates={};self.stats=defaultdict(int)
  for c in self.cnf:self.add(c)
  self.false=self.And(1,-1);self.true=-self.false;self.rup((self.true,))
 def add(self,c):
  c=canon(c);i=len(self.db);self.db.append(c);self.idx.setdefault(c,i)
  for a in c:self.occ[a].append(i)
  if len(c)<=1:self.units.append(i)
  return i
 def And(self,a,b):
  if a==b:return a
  if hasattr(self,'false'):
   if a==self.false or b==self.false or a==-b:return self.false
   if a==self.true:return b
   if b==self.true:return a
  key=tuple(sorted((a,b)))
  if key in self.gates:return self.gates[key]
  self.n+=1;z=self.n;self.gates[key]=z;self.rec.append(['e',z,a,b]);self.stats['extensions']+=1
  self.add((-z,a));self.add((-z,b));self.add((z,-a,-b));return z
 def Or(self,a,b):return -self.And(-a,-b)
 def AndAll(self,xs):
  a=self.true
  for x in xs:a=self.And(a,x)
  return a
 def OrAll(self,xs):
  a=self.false
  for x in xs:a=self.Or(a,x)
  return a
 def rup(self,c):
  c=canon(c)
  if c in self.idx:return self.idx[c]
  if any(-a in c for a in c):
   self.rec.append(['t',list(c)]);self.stats['tautologies']+=1;return self.add(c)
  a={};q=deque();hints=[]
  def assign(x):
   v=abs(x); b=x>0
   if v in a:return a[v]==b
   a[v]=b;q.append(x);return True
  def status(l):
   v=abs(l)
   if v not in a:return None
   return a[v]==(l>0)
  for l in c:assert assign(-l)
  def visit(i):
   cl=self.db[i];u=[]
   for l in cl:
    s=status(l)
    if s is True:return True
    if s is None:u.append(l)
   if not u:hints.append(i);return False
   if len(u)==1:
    hints.append(i);return assign(u[0])
   return True
  for i in self.units:
   if not visit(i):break
  else:
   while q:
    l=q.popleft()
    for i in self.occ[-l]:
     if not visit(i):break
    else:continue
    break
   else:raise AssertionError(('NOT RUP',c,len(self.db)))
  self.rec.append(['r',list(c),hints]);self.stats['rup']+=1;self.stats['hints']+=len(hints)
  return self.add(c)
@dataclass
class Vec:
 bits:tuple
 flags:dict
 domain:int
class Arith:
 def __init__(self,er,M,guard):
  self.E=er;self.M=M;self.guard=guard;self.width=(M-1).bit_length();self.cache={};self.consts={}
 def prove(self,c):return self.E.rup(tuple(c)+(self.guard,))
 def eqflag(self,bits,r):return self.E.AndAll(x if r>>j&1 else -x for j,x in enumerate(bits))
 def split(self,concl,bases,filters=()):
  def go(i,assum):
   target=canon(tuple(concl)+tuple(-l for l in assum)+(self.guard,))
   if target in self.E.idx:return self.E.idx[target]
   if i==len(bases):return self.prove(tuple(concl)+tuple(-l for l in assum))
   for x in bases[i].flags.values():go(i+1,assum+(x,))
   return self.prove(tuple(concl)+tuple(-l for l in assum))
  return go(0,())
 def bitsplit(self,concl,bits):
  def go(i,assum):
   if i==len(bits):return self.prove(tuple(concl)+tuple(-l for l in assum))
   go(i+1,assum+(bits[i],));go(i+1,assum+(-bits[i],));return self.prove(tuple(concl)+tuple(-l for l in assum))
  return go(0,())
 def from_bits(self,bits,support,exclusion_bits=None):
  flags={r:self.eqflag(bits,r) for r in support}
  if exclusion_bits is not None:self.bitsplit(tuple(flags.values()),exclusion_bits)
  else:self.prove(tuple(flags.values()))
  return Vec(tuple(bits),flags,self.prove(tuple(flags.values())))
 def const(self,r):
  r%=self.M
  if r not in self.consts:
   self.consts[r]=self.from_bits(tuple(self.E.true if r>>i&1 else self.E.false for i in range(self.width)),[r])
  return self.consts[r]
 def op(self,a,b,op):
  key=(a.bits,b.bits,op)
  if key in self.cache:return self.cache[key]
  fun={'add':lambda x,y:x+y,'mul':lambda x,y:x*y,'sub':lambda x,y:x-y}[op]
  vals=[(self.E.And(x,y),fun(i,j)%self.M) for i,x in a.flags.items() for j,y in b.flags.items()]
  bits=tuple(self.E.OrAll(t for t,r in vals if r>>k&1) for k in range(self.width))
  support=sorted(set(r for _,r in vals));flags={r:self.eqflag(bits,r) for r in support}
  domain=self.split(tuple(flags.values()),[a,b]);out=Vec(bits,flags,domain);self.cache[key]=out;return out
 def add(self,a,b):return self.op(a,b,'add')
 def mul(self,a,b):return self.op(a,b,'mul')
 def sub(self,a,b):return self.op(a,b,'sub')
 def equiv(self,a,b,bases):
  for x,y in zip(a.bits,b.bits):
   if x!=y:
    for c in ((-x,y),(x,-y)):
     try:self.prove(c)
     except AssertionError:self.split(c,bases)
 def value(self,a,r,base_bits=None):
  if r not in a.flags: self.prove(());return
  if base_bits is not None:self.bitsplit((a.flags[r],),base_bits)
  else:self.prove((a.flags[r],))

def graph(n):return sorted({tuple(sorted((v,(v+1)%n))) for v in range(n)}|({(v,v+n//2) for v in range(n//2)} if n%2==0 and n>=4 else set()))
def gen_row(n,p,offset,guard):
 E=graph(n);w=1 if p==2 else 2;bits={e:tuple(offset+j*w+b+1 for b in range(w)) for j,e in enumerate(E)};clauses=[];vertices=[]
 for v in range(n):
  inc=[(e,1 if e[0]==v else -1) for e in E if v in e];local=[x for e,_ in inc for x in bits[e]];c=int(v==0)
  for bs in itertools.product((0,1),repeat=len(local)):
   env=dict(zip(local,bs));vals={e:sum(2**i*env[x] for i,x in enumerate(bits[e])) for e,_ in inc}
   if any(z>=p for z in vals.values()) or (sum(sign*vals[e] for e,sign in inc)-c)%p:
    clauses.append((guard,)+tuple(-x if env[x] else x for x in local))
  vertices.append((inc,local,c))
 return E,bits,vertices,clauses,offset+len(E)*w
@dataclass
class Tree:
 value:Vec
 leaves:tuple
 left:object=None
 right:object=None

def node(A,a,b):return Tree(A.add(a.value,b.value),a.leaves+b.leaves,a,b)
def fold(A,ls):
 assert ls
 t=ls[0]
 for x in ls[1:]:t=node(A,t,x)
 return t

def flatten(A,t):
 if t.left is None:return [t],t
 al,aa=flatten(A,t.left);bl,bb=flatten(A,t.right)
 old=node(A,aa,bb);A.equiv(t.value,old.value,[aa.value,bb.value])
 def merge(x,ys):
  if len(ys)==1:return node(A,x,ys[0])
  pre=fold(A,ys[:-1]);last=ys[-1]
  lhs=node(A,x,node(A,pre,last));mid=node(A,node(A,x,pre),last)
  A.equiv(lhs.value,mid.value,[x.value,pre.value,last.value])
  y=merge(x,ys[:-1]);rhs=node(A,y,last)
  A.equiv(mid.value,rhs.value,[y.value,last.value]);return rhs
 out=merge(aa,bl);A.equiv(old.value,out.value,[out.value]);return al+bl,out

def sorted_fold(A,ls):
 current=fold(A,ls)
 for i in range(1,len(ls)):
  j=i
  while j>0 and ls[j-1].leaves[0]>ls[j].leaves[0]:
   a,b=ls[j-1],ls[j]
   if j==1:
    old=node(A,a,b);new=node(A,b,a);A.equiv(old.value,new.value,[a.value,b.value])
   else:
    pre=fold(A,ls[:j-1]);old=node(A,node(A,pre,a),b);new=node(A,node(A,pre,b),a);A.equiv(old.value,new.value,[pre.value,a.value,b.value])
   for z in ls[j+1:]:
    old=node(A,old,z);new=node(A,new,z);A.equiv(old.value,new.value,[new.left.value,z.value])
   ls[j-1],ls[j]=ls[j],ls[j-1];current=new;j-=1
 return current

def prove_row(er,n,p,guard,offset,M,amplified):
 E,bits,vertices,_,_=gen_row(n,p,offset,guard);A=Arith(er,M,guard);edge={}
 for e in E:
  raw=bits[e];bs=raw+tuple(er.false for _ in range(A.width-len(raw)))
  if p==3:
   inc,local,_=vertices[e[0]];A.bitsplit((-raw[0],-raw[1]),local)
  edge[e]=A.from_bits(bs,range(p),raw)
 def leaf(e,sign):
  v=edge[e]
  if sign<0:v=A.sub(A.const(0),v)
  return Tree(v,((E.index(e),sign),))
 vt=[];ql=[]
 for inc,local,c in vertices:
  t=fold(A,[leaf(e,sign) for e,sign in inc]);vt.append(t)
  if not amplified:A.value(t.value,c,local)
  else:
   vals=[]
   for bs in itertools.product((0,1),repeat=len(local)):
    env=dict(zip(local,bs));z=[sum(2**i*env[x] for i,x in enumerate(bits[e])) for e,_ in inc]
    if all(x<p for x in z) and (sum(sign*x for (_,sign),x in zip(inc,z))-c)%p==0:q=(sum(sign*x for (_,sign),x in zip(inc,z))-c)//p
    else:q=0
    vals.append((er.AndAll(x if env[x] else -x for x in local),q%M))
   qb=tuple(er.OrAll(a for a,q in vals if q>>j&1) for j in range(A.width))
   q=A.from_bits(qb,sorted(set(q for _,q in vals)),local);ql.append(q)
   expected=A.add(A.mul(A.const(p),q),A.const(c));A.equiv(t.value,expected,[edge[e] for e,_ in inc])
 whole=fold(A,vt);flat,fl=flatten(A,whole);sort=sorted_fold(A,flat[:]);pairs=[]
 for e in E:
  pair=node(A,leaf(e,-1),leaf(e,1));A.value(pair.value,0,bits[e]);pairs.append(pair)
 grouped=fold(A,pairs);flat2,fl2=flatten(A,grouped)
 assert tuple(x.leaves for x in flat2)==tuple(sorted(x.leaves for x in flat))
 A.equiv(sort.value,fl2.value,[sort.value]);A.equiv(whole.value,grouped.value,[grouped.value]);A.value(grouped.value,0);A.value(whole.value,0)
 if not amplified:
  A.value(whole.value,1);A.prove(())
 else:
  pref=vt[0].value; qtotal=ql[0]; target=A.add(A.mul(A.const(p),qtotal),A.const(1));A.equiv(pref,target,[qtotal])
  for j in range(1,len(vt)):
   oldq=qtotal; qtotal=A.add(oldq,ql[j]);pref=A.add(pref,vt[j].value)
   target=A.add(A.mul(A.const(p),qtotal),A.const(1));A.equiv(pref,target,[oldq,ql[j]])
  assert pref.bits==whole.value.bits
  A.value(target,0)
  Q=A.sub(A.const(0),qtotal);w=A.mul(A.const(p),Q)
  A.split((w.flags[1],),[qtotal]) if 1 in w.flags else A.prove(())
  # Important historical limitation: guard may already be refuted before powers.
  k=(n+2).bit_length()-1;poww=A.const(1);powq=A.const(1)
  for _ in range(k):poww=A.mul(poww,w);powq=A.mul(powq,Q)
  rhs=A.mul(A.const(p**k),powq);A.equiv(poww,rhs,[Q]);A.value(rhs,0)
  weight=3 if p==2 else 2;weighted=A.mul(A.const(weight**k),poww);A.value(weighted,0)
  if weight**k%M in weighted.flags:A.value(weighted,weight**k%M)
  else:A.prove(())
  A.prove(())

def run(n,amp,path,branch=False):
 guard=1;_,_,_,c,off=gen_row(n,2,1,guard);_,_,_,c3,end=gen_row(n,3,off,-guard)
 er=ER(c+c3,end);k=(n+2).bit_length()-1;t=time.time()
 prove_row(er,n,2,guard,1,2**k if amp else 2,amp);print('row2 done',len(er.rec),flush=True)
 if not branch:prove_row(er,n,3,-guard,off,3**k if amp else 3,amp)
 terminal=er.rup((guard,) if branch else ())
 obj={'format':'ER-RUP-v1','n_input':end,'cnf':[list(c) for c in er.cnf],'proof':er.rec,'n':n,'k':k,'amplified':amp}
 if branch:obj.update(terminal=terminal,target=[guard],branch='mod2^k only')
 raw=json.dumps(obj,separators=(',',':')).encode();open(path,'wb').write(raw)
 print('n',n,'k',k,'amplified',amp,'records',len(er.rec),'clauses',len(er.db),'variables',er.n,'bytes',len(raw),'sec',round(time.time()-t,2),dict(er.stats),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),bool(int(sys.argv[2])),sys.argv[3],len(sys.argv)>4 and sys.argv[4]=='branch')
