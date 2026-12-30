"""Actual native bounded-game subfamily: one distinct wrong SAT raw per code.
Fallback exact finite legal SAT trie for all raw words <=L. Exponential family
compiler is paid (not claiming poly(h) solver). Each active input exactly one
literal low destination bit in fixed table, comparator consumes physical input.
"""
from itertools import product
def legal_cnfs(J):
 def lits(n):
  yield (),0
  for k in range(1,n-1):
   for p in (False,True):
    for rest,l in lits(n-k-2):
     yield ((k-1,p),)+rest,k+2+l
 def cnfs(n):
  yield ()
  if n>=2:
   for cl,l in lits(n-2):
    for cs in cnfs(n-2-l):
     yield (cl,)+cs
 return list(cnfs(J))
def witness(N,F,C):
 n=max((i for cl in C for i,_ in cl),default=-1)+1
 return next((w for w in product(range(2),repeat=n) if N.raw_verify(F,w)),None)
class Family:
 def __init__(self,N,h):
  self.N=N;self.h=h;self.L=6+9*h
  self.template=tuple(N.encode_formula([[(0,True)]*h]))
  assert len(self.template)==self.L
  # Variable sign bits: token positive 010 → negative 011, final bit.
  self.var=[]
  for i in range(h):
   F=tuple(N.encode_formula([[(0,j!=i) for j in range(h)]]))
   d=[i for i,(a,b) in enumerate(zip(self.template,F))if a!=b]
   assert len(d)==1 and self.template[d[0]-1]==1
   self.var.append(d[0])
  self.CNFs=legal_cnfs(self.L//3);self.sat={};self.legal={}
  for C in self.CNFs:
   F=tuple(N.encode_formula(C));w=witness(N,F,C)
   self.legal[F]=w
   if w is not None:self.sat[F]=w
  # Trie states for all satisfiable legal actual raw words, exact length end.
  prefixes={()}
  for F in self.sat:
   prefixes.update(F[:i]for i in range(len(F)+1))
  self.next=1;self.cmp=[self.fresh()for _ in range(self.L+1)]
  self.back=self.fresh();self.trie={p:self.fresh()for p in sorted(prefixes,key=lambda x:(len(x),x))}
  self.pairs=[]
  for _ in self.var:
   if self.next%2:self.fresh()
   self.pairs.append((self.fresh(),self.fresh()))
  self.q=self.next
  self.default=N.Row(self.q+1,(0,)*5+(1,)*6)
  self.rows=[self.default]*(self.q*N.SCAN_D)
  self.put(0,0,self.cmp[0],2)
  for i,b in enumerate(self.template):
   if i in self.var:
    # Handled by paired destination states, not cmp[i].
    continue
   if i+1 in self.var:
    j=self.var.index(i+1);u,v=self.pairs[j]
    self.put(self.cmp[i],b+1,u,2)
    for val,state in enumerate((u,v)):
     for a in range(4):
      self.put(state,a,self.cmp[i+2] if a==val+1 else self.back,2 if a==val+1 else 1)
    for a in range(4):
     if a!=b+1:self.put(self.cmp[i],a,self.back)
   else:
    for a in range(4):
     self.put(self.cmp[i],a,self.cmp[i+1]if a==b+1 else self.back,2 if a==b+1 else 1)
  for a in range(4):self.put(self.cmp[-1],a,self.q+1 if a==3 else self.back)
  for a in range(4):self.put(self.back,a,self.trie[()]if a==0 else self.back,2 if a==0 else 0)
  for p,s in self.trie.items():
   for b in (0,1):
    child=self.trie.get(p+(b,))
    self.put(s,b+1,child if child is not None else self.q+1,2 if child is not None else 1)
   self.put(s,3,self.q if p in self.sat else self.q+1)
  self.rl=N.width(self.q)+22
  self.E=bytearray(b'\x01'*self.q+b'\x00'+self.rowbits(self.default)*len(self.rows)+b'\x01')
  for i,r in enumerate(self.rows):
   if r!=self.default:self.E[self.q+1+i*self.rl:self.q+1+(i+1)*self.rl]=self.rowbits(r)
  self.pos=[]
  for i in self.var:
   j=self.ri(self.cmp[i-1],2)
   self.pos.append(self.q+1+j*self.rl+N.width(self.q)-1)
  assert all(not self.E[p] for p in self.pos)
 def fresh(self):
  s=self.next;self.next+=1;return s
 def ri(self,s,a):return self.N.scan_index(s,a,(0,)*5)
 def put(self,s,a,d,move=1):self.rows[self.ri(s,a)]=self.N.Row(d,(0,)*5+(move,1,1,1,1,1))
 def rowbits(self,r):
  N=self.N;return bytes(N.bits(r.dest,N.width(self.q)))+bytes(z for a in r.actions for z in N.bits(a,2))
 def choose(self,x):
  for i,b in enumerate(x):
   self.E[self.pos[i]]=b;self.put(self.cmp[self.var[i]-1],2,self.pairs[i][b],2)
   j=self.ri(self.cmp[self.var[i]-1],2)
   assert self.E[self.q+1+j*self.rl:self.q+1+(j+1)*self.rl]==self.rowbits(self.rows[j])
 def missed(self,x):return tuple(self.N.encode_formula([[(0,not b)for b in x]]))
 def run(self,F,Q=None):
  N=self.N;M=N.Machine(F,5,self.q,lambda s,a,w:self.rows[N.scan_index(s,a,w)])
  H=[] if Q is None else [Q.snap(M)]
  while M.s<self.q:
   M.step()
   if Q is not None:H.append(Q.snap(M))
   assert M.t<4*(self.L+2)+10
  return M.s==self.q,M.t,H
