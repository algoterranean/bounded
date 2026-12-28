import random
rng=random.Random(1467)
class Lazy:
 def __init__(self,S):
  self.S=S;self.labels={0:''};self.orphan={1};self.d={(1,0):1,(1,1):1};self.A={0:False,1:False};self.probes=set()
 def truth(self,s):return s.count('1')%2!=0
 def quarantine(self,s):
  self.orphan.add(s);self.d[s,0]=self.d[s,1]=s;self.A[s]=False
 def child(self,s,b):
  if (s,b) not in self.d:
   a=next(i for i in range(self.S) if i not in self.labels and i not in self.orphan)
   self.labels[a]=self.labels[s]+str(b);self.A[a]=self.truth(self.labels[a]);self.d[s,b]=a
  return self.d[s,b]
 def read(self,s,f):
  self.probes.add((s,f))
  if s not in self.labels and s not in self.orphan:self.quarantine(s)
  if f==2:return int(self.A[s])
  if s in self.orphan:return self.d[s,f]
  return self.child(s,f)
 def run(self,F):
  out=[0];s=0
  for b in F:
   s=self.child(s,int(b));out.append(s)
  return tuple(out)+(self.S if self.A[s] else self.S+1,)
 def complete(self):
  for s in range(self.S):
   if s not in self.labels and s not in self.orphan:self.quarantine(s)
   elif s in self.labels:
    for b in range(2):self.d.setdefault((s,b),1)
  return self.d,self.A
S=150;N=0;histories=0;probes=0
for _ in range(500):
 Q=Lazy(S); readlog=[]; runs=[];L=0;past=[]
 for r in range(4):
  # Adaptive white-box code inspection, including named prior physical states.
  s=rng.randrange(S);bits=[]
  for k in range(12):
   f=rng.randrange(3);v=Q.read(s,f);readlog.append((s,f,v));bits.append(str(v%2))
   s=(s+v+sum(past)+rng.randrange(7))%S
  F=''.join(bits[:10]);L+=len(F)
  trace=Q.run(F);runs.append((F,trace));past=list(trace)
 assert 2+len(Q.probes)+L<=S
 assert len(Q.labels)+len(Q.orphan)<=2+len(Q.probes)+L
 d,A=Q.complete()
 for s,f,v in readlog:
  assert (int(A[s]) if f==2 else d[s,f])==v
 for F,tr in runs:
  s=0;t=[s]
  for b in F:s=d[s,int(b)];t.append(s)
  t.append(S if A[s] else S+1)
  assert tuple(t)==tr and A[s]==Q.truth(F)
 N+=1;histories+=len(runs);probes+=len(readlog)
print(N,'lazy constructions;',histories,'preserved trajectories;',probes,'preserved field read values')
