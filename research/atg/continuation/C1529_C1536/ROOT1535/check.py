from itertools import product,combinations
from random import Random
rng=Random(1535)
def raw(f):
 z=[]
 for c in f:
  z.extend((0,0,0))
  for j,p in c:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
  z.extend((0,0,1))
 return tuple(z+[1])
def parse_raw(z):
 i=0;f=[]
 while i != len(z)-1:
  assert z[i:i+3]==(0,0,0);i+=3;c=[]
  while z[i:i+3]!=(0,0,1):
   assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
   while z[i:i+3]==(1,0,0):j+=1;i+=3
   assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
  i+=3;f.append(c)
 return f
def val(f,x): return all(any(x[j]==p for j,p in cl) for cl in f)
class Builder:
 def __init__(self,n):self.n=n;self.ops=[];self.cl=[]
 def gate(self,op,ins):
  ins=tuple(ins);y=self.n+len(self.ops);self.ops.append((op,ins))
  if op=='not':
   x,=ins;self.cl += [[(y,False),(x,False)],[(y,True),(x,True)]]
  elif op=='and':
   self.cl += [[(y,False),(x,True)] for x in ins]
   self.cl += [[(y,True)]+[(x,False) for x in ins]]
  elif op=='or':
   self.cl += [[(y,True),(x,False)] for x in ins]
   self.cl += [[(y,False)]+[(x,True) for x in ins]]
  return y
 def neg(self,x):return self.gate('not',(x,))
 def AND(self,ins):return self.gate('and',ins)
 def OR(self,ins):return self.gate('or',ins)
 def eqwords(self,x,y):
  return self.AND(self.OR((self.AND((a,b)),self.AND((self.neg(a),self.neg(b))))) for a,b in zip(x,y))
 def member(self,x,F):
  return self.AND(self.OR(x[j] if p else self.neg(x[j]) for j,p in cl) for cl in F)
 def evaluate(self,a):
  a=list(a);assert len(a)==self.n
  for op,ins in self.ops:
   a.append(int(not a[ins[0]]) if op=='not' else int(all(a[x] for x in ins)) if op=='and' else int(any(a[x] for x in ins)))
  return a
 def finish(self,out):
  self.cl.append([(out,True)])
  self.cl += [[(i,True),(i,False)] for i in range(self.n+len(self.ops))]
  assert parse_raw(raw(self.cl))==self.cl
  return self.cl
def genC(t,n=9):
 c=[]
 for i in range(n):
  op=rng.choice(('not','and','or'))
  ins=tuple(rng.randrange(t+i) for _ in range(1 if op=='not' else rng.randrange(4)))
  c.append((op,ins))
 return c
def evalC(C,b):
 a=list(b)
 for op,ins in C:
  a.append(not a[ins[0]] if op=='not' else all(a[i] for i in ins) if op=='and' else any(a[i] for i in ins))
 return bool(a[-1])
def typ(B,x):
 return tuple(tuple(val(F,w) for F in B) for w in x)
def bits(B,x):
 return tuple(z for c in typ(B,x) for z in c)+tuple(x[i]==x[j] for i,j in combinations(range(len(x)),2))
def compileF(B,C,L,s):
 b=Builder(L*s)
 slots=[tuple(range(i*L,(i+1)*L)) for i in range(s)]
 g=[b.member(w,F) for w in slots for F in B]+[b.eqwords(slots[i],slots[j]) for i,j in combinations(range(s),2)]
 for op,ins in C:g.append(b.gate(op,tuple(g[i] for i in ins)))
 return b,b.finish(g[-1])
def compileType(B,L,sg,d):
 b=Builder(L*d)
 slots=[tuple(range(i*L,(i+1)*L)) for i in range(d)]
 req=[]
 for w in slots:
  for F,bit in zip(B,sg):
   g=b.member(w,F);req.append(g if bit else b.neg(g))
 for i,j in combinations(range(d),2):req.append(b.neg(b.eqwords(slots[i],slots[j])))
 return b,b.finish(b.AND(req))
def partitions(s):
 for pi in product(range(s),repeat=s):
  if pi[0]!=0:continue
  if all(pi[i]<=1+max(pi[:i]) for i in range(1,s)):
   yield pi
def canon_part(x):
 d={}
 for w in x:
  if w not in d:d[w]=len(d)
 return tuple(d[w] for w in x)
L=2;s=3;k=2
words=list(product((0,1),repeat=L))
signatures=list(product((False,True),repeat=k))
bases=[
 [[(0,True)]],
 [[(1,False)]],
 [[(0,True),(1,True)]],
 [[(0,False),(1,True)]],
 [[(0,True)],[(1,False)]],
 [[]],[]]
controls=[0,0,0,0,0]
for z in range(24):
 B=[rng.choice(bases) for j in range(k)]
 C=genC(k*s+s*(s-1)//2)
 builder,F=compileF(B,C,L,s)
 cells={sg:[w for w in words if tuple(val(F,w) for F in B)==sg] for sg in signatures}
 # Accepted symbolic branches from partitions and cell labels
 accepted={}
 for pi in partitions(s):
  for sg in product(signatures,repeat=max(pi)+1):
   bi=tuple(b for i in pi for b in sg[i])+tuple(pi[i]==pi[j] for i,j in combinations(range(s),2))
   if evalC(C,bi):
    counts={a:sg.count(a) for a in signatures}
    accepted[(pi,sg)]=counts
    if all(len(cells[a])>=d for a,d in counts.items()):
     # section from all typed distinct witnesses
     allot={}
     for a,d in counts.items():
      indices=[j for j,v in enumerate(sg) if v==a]
      for j,w in zip(indices,cells[a][:d]):allot[j]=w
      if d:
       mb,MF=compileType(B,L,a,d)
       assert val(MF,mb.evaluate([bit for w in cells[a][:d] for bit in w]))
       controls[3]+=1
     x=tuple(allot[j] for j in pi)
     actual=builder.evaluate([b for w in x for b in w])
     assert val(F,actual) and bits(B,x)==bi
     controls[1]+=1
 # actual F witnesses -> canonical partition and old type witnesses
 num=0
 for x in product(words,repeat=s):
  y=builder.evaluate([b for w in x for b in w])
  assert val(F,y)==evalC(C,bits(B,x))
  controls[0]+=1
  if val(F,y):
   num+=1;pi=canon_part(x)
   sg=tuple(tuple(val(f,x[pi.index(j)]) for f in B) for j in range(max(pi)+1))
   assert (pi,sg) in accepted
   for a,d in accepted[pi,sg].items():
    if d:
     distinct=list(dict.fromkeys(w for w in x if tuple(val(f,w) for f in B)==a))
     assert len(distinct)==d
     mb,MF=compileType(B,L,a,d)
     assert val(MF,mb.evaluate([i for w in distinct for i in w]))
   controls[2]+=1
 assert bool(num)==any(all(len(cells[a])>=d for a,d in c.items()) for c in accepted.values())
 controls[4]+=1
# exact local gate check on all finite truth possibilities
for op in ('and','or','not'):
 for a in product((0,1),repeat=1 if op=='not' else 3):
  b=Builder(len(a));b.gate(op,range(len(a)))
  for v in (0,1):
   assert val(b.cl,list(a)+[v])==(b.evaluate(a)[-1]==v)
# larger explicit 1000-gate dynamic control circuit, slot count unchanged
B=bases[:2]; t=k*s+s*(s-1)//2
C=[('or',(0,2))]+[('not',(t+i-1,)) for i in range(1,1000)]
b,F=compileF(B,C,L,s);x=(words[0],words[1],words[2])
assert val(F,b.evaluate([a for w in x for a in w]))==evalC(C,bits(B,x))
print('actual slot evaluations, exact sections, projections, refined raw type witnesses, normal forms:',*controls)
print('1000-gate control verified')
