"""Polynomial-state unique-fault native family. Actual universal exhaustive
CNF decision fallback on paid width M: assignment tape, binary carry loop,
literal unary parser, raw rewind. Exponential runtime, not a P solver.
"""
from collections import deque
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3145_C3152/R3145'))
from missed_family import legal_cnfs,witness
YES=('yes',);NO=('no',)
def act(raw=1,write=None,move=1):return raw,write,move
def tok(kind,args=(),bits=()):return ('tok',kind,args,bits)
def rewind(done):return ('rew',done)
def step(s,a,w,M):
 op=s[0]
 if op=='backstart':
  if a==0:return ('init',M),act(move=2)
  return s,act(raw=0)
 if op=='init':
  n=s[1]
  if n:return ('init',n-1),act(write=1,move=2)
  return rewind(('trial',)),act(move=0)
 if op=='rew':
  if w==0:return s[1],act()
  return s,act(move=0)
 if op=='trial':
  if a!=0:return NO,act()
  return ('open',),act(raw=2)
 if op=='open':
  if a==3:return YES,act()
  return tok('open'),act()
 if op=='tok':
  kind,args,bits=s[1:]
  if a not in (1,2):return NO,act()
  p=bits+(a-1,)
  if len(p)<3:return tok(kind,args,p),act(raw=2)
  t=4*p[0]+2*p[1]+p[2]
  if kind=='open':
   if t!=0:return NO,act()
   return tok('lit',(False,)),act(raw=2)
  if kind=='lit':
   ok=args[0]
   if t==1:return (('open',)if ok else ('fail',)),act(raw=2)
   if t not in (2,3):return NO,act()
   return tok('name',(ok,t==2,False)),act(raw=2)
  if kind=='name':
   ok,positive,seen=args
   if t==4:
    # Work head=0 blank is allowed only before first stroke, otherwise
    # blank means beyond the paid M assignment coordinates.
    if seen and w==0:return NO,act()
    return tok('name',(ok,positive,True)),act(raw=2,move=2)
   if t!=5 or not seen or w not in (1,2):return NO,act()
   ok=ok or (w==2 if positive else w==1)
   return rewind(tok('lit',(ok,))),act(raw=2)
 if op=='fail':
  if a==0:return ('inc',),act(move=2)
  return s,act(raw=0)
 if op=='inc':
  if w==1:return rewind(('trial',)),act(write=2)
  if w==2:return s,act(write=1,move=2)
  return NO,act()
 raise AssertionError(s)
def states(M):
 ss=[('backstart',)];idx={ss[0]:0};todo=deque(ss)
 while todo:
  s=todo.popleft()
  for a,w in product(range(4),range(3)):
   t,_=step(s,a,w,M)
   if t not in (YES,NO) and t not in idx:idx[t]=len(ss);ss.append(t);todo.append(t)
 return ss,idx
class Family:
 def __init__(self,N,h):
  self.N=N;self.h=h;self.L=6+9*h;self.M=max(1,(self.L-12)//3)
  self.template=self.missed((0,)*h);self.var=[]
  for i in range(h):
   F=self.missed(tuple(int(j==i)for j in range(h)))
   d=[i for i,(a,b) in enumerate(zip(self.template,F))if a!=b]
   assert len(d)==1 and self.template[d[0]-1]==1;self.var.append(d[0])
  self.next=1;self.cmp=[self.fresh()for _ in range(self.L+1)]
  ss,idx=states(self.M);self.parser_states=len(ss);base=self.next;self.next+=len(ss)
  self.back=base+idx[('backstart',)]
  self.pairs=[]
  for _ in self.var:
   if self.next%2:self.fresh()
   self.pairs.append((self.fresh(),self.fresh()))
  self.q=self.next;self.default=N.Row(self.q+1,(0,)*5+(1,)*6);self.rows=[self.default]*(self.q*N.SCAN_D)
  for s in ss:
   for a,w in product(range(4),range(3)):
    t,(rm,wr,wm)=step(s,a,w,self.M)
    dest=self.q if t==YES else self.q+1 if t==NO else base+idx[t]
    self.rows[N.scan_index(base+idx[s],a,(w,0,0,0,0))]=N.Row(dest,(w if wr is None else wr,0,0,0,0,rm,wm,1,1,1,1))
  self.put(0,0,self.cmp[0],2)
  for i,b in enumerate(self.template):
   if i in self.var:continue
   if i+1 in self.var:
    j=self.var.index(i+1);u,v=self.pairs[j];self.put(self.cmp[i],b+1,u,2)
    for val,state in enumerate((u,v)):
     for a in range(4):
      self.put(state,a,self.cmp[i+2] if a==val+1 else self.back,2 if a==val+1 else 1)
    for a in range(4):
     if a!=b+1:self.put(self.cmp[i],a,self.back)
   else:
    for a in range(4):
     self.put(self.cmp[i],a,self.cmp[i+1]if a==b+1 else self.back,2 if a==b+1 else 1)
  for a in range(4):self.put(self.cmp[-1],a,self.q+1 if a==3 else self.back)
  self.rl=N.width(self.q)+22
  self.E=bytearray(b'\x01'*self.q+b'\x00'+self.rowbits(self.default)*len(self.rows)+b'\x01')
  for i,r in enumerate(self.rows):
   if r!=self.default:self.E[self.q+1+i*self.rl:self.q+1+(i+1)*self.rl]=self.rowbits(r)
  self.pos=[self.q+1+self.ri(self.cmp[i-1],2)*self.rl+N.width(self.q)-1 for i in self.var]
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
 def bound(self):return 30*(self.L+self.M+2)*(2**self.M+1)
 def degree(self):return self.bound().bit_length()+1
 def run(self,F,Q=None):
  N=self.N;M=N.Machine(F,5,self.q,lambda s,a,w:self.rows[N.scan_index(s,a,w)])
  H=[] if Q is None else [Q.snap(M)]
  while M.s<self.q:
   M.step()
   if Q is not None:H.append(Q.snap(M))
   assert M.t<=self.bound()
  return M.s==self.q,M.t,H
