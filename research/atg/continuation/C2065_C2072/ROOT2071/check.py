import importlib.util,sys,itertools,math,random
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
from itertools import product
def addrelation(clauses,ins,out,func):
 for b in product([0,1],repeat=len(ins)+1):
  if b[-1]!=func(b[:-1]):clauses.append(tuple((v,1-bit) for v,bit in zip(ins+[out],b)))
def run(n,gates,x):
 state=list(x);trace=list(x)
 for typ,t,c in gates:
  v=state[t]^(1 if typ==0 else state[c])
  state[t]=v;trace.append(v)
 return tuple(state),tuple(trace)
def formula(n,gates,y,prefix):
 state=list(range(n));clauses=[]
 for j,(typ,t,c) in enumerate(gates):
  out=n+j
  if typ==0:addrelation(clauses,[state[t]],out,lambda b:1^b[0])
  else:addrelation(clauses,[state[t],state[c]],out,lambda b:b[0]^b[1])
  state[t]=out
 clauses.extend(((i,b),) for i,b in zip(state,y))
 clauses.extend(((i,b),) for i,b in enumerate(prefix))
 return raw.encode(tuple(clauses))
rng=random.Random(2071)
ct=0;positive=negative=0
for n in range(2,7):
 for j in range(7):
  gates=[]
  for _ in range(8):
   t,c=rng.sample(range(n),2);gates.append((rng.randrange(2),t,c))
  xs=list(product([0,1],repeat=n)); table={run(n,gates,x)[0]:(x,run(n,gates,x)[1]) for x in xs}
  assert len(table)==len(xs)
  for y,(x,w) in table.items():
   for i in range(n+1):
    good=formula(n,gates,y,x[:i]);assert raw.verify(good,raw.mark(w));ct+=1
   # Two toy decision policies, one rejects positive, another accepts negative.
   for policy in ('all_no','all_yes'):
    pfx=()
    for i in range(n):
     p0=pfx+(0,)
     f0=formula(n,gates,y,p0)
     truth=x[:i+1]==p0
     guess=(policy=='all_yes')
     if guess!=truth:
      if truth:
       assert raw.verify(f0,raw.mark(w));positive+=1
      else:
       # Exhaust original source witnesses; none project to this prefix.
       assert not any(run(n,gates,v)[0]==y and v[:i+1]==p0 for v in xs);negative+=1
      break
     pfx=p0 if guess else pfx+(1,)
assert positive and negative
print('actual marked raw inversion lifts',ct,'toy true-positive missed',positive,'toy negative false-YES',negative)
count=0
for _ in range(20000):
 n=rng.randrange(16,100000); A=rng.randrange(1,6);lb=(n+2).bit_length()
 d=rng.randrange(1,max(2,A*n//lb+1))
 if d*lb>A*n:continue
 K=4096; m=K*n; p=rng.randrange(1,6)
 # query raw polynomial exponent p, log bound measured using actual integers
 assert d*((m+2).bit_length()*p+2) <= (A*p*(K.bit_length()+4)+2)*n
 count+=1
print('degree floor explicit log budget checks',count)
