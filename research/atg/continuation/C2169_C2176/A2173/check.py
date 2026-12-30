import hashlib,json
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2161_C2168/A2165/check.py';s=p.read_text().split('for m in (0,1,2):')[0]
s=s.replace("X=A['Cert'](n,C);","X=DAGCert(n,C);capture.append(X);").replace("def ck(c,p):assert X.calc(c)==p;return c","def ck(c,p):return X.claim(c,p)")
D={'__file__':str(p.resolve())};exec(s,D)
A=D['A'];B=D['B'];capture=[];tags=[];old=A['span_coeff']
def span(L,T):
 idx=old(L,T)
 enc=lambda t:(t[0]<<1)|t[1]
 if idx is None:
  assert len(B.basis(enc(t) for t in L+[T]))>len(B.basis(enc(t) for t in L))
 else:
  assert D['xs'](enc(t) for j,t in enumerate(L) if idx>>j&1)==enc(T)
 tags.append((tuple(L),T,idx));return idx
A['span_coeff']=span
class GateRing:
 def __init__(self,n):
  self.n=n;self.nodes=[('zero',),('one',)];self.ids={x:i for i,x in enumerate(self.nodes)};self.zero=0;self.one=1
 def gate(self,*op):
  if op in self.ids:return self.ids[op]
  i=len(self.nodes);self.nodes.append(op);self.ids[op]=i;return i
 def var(self,i):return self.gate('var',i)
 def plus(self,*ps):
  v=0
  for x in ps:
   if x==0:continue
   if v==0:v=x
   elif v==x:v=0
   else:v=self.gate('add',*sorted((v,x)))
  return v
 def mul(self,a,b):
  if a==0 or b==0:return 0
  if a==1:return b
  if b==1:return a
  return self.gate('mul',*sorted((a,b)))
 def times(self,*ps):
  v=1
  for x in ps:v=self.mul(v,x)
  return v
 def bit(self,b):return int(bool(b))
 def lin(self,v,b=0):return self.plus(self.bit(b),*(self.var(i) for i in range(self.n) if v>>i&1))
class DAGCert:
 def __init__(self,n,C):
  self.n=n;self.C=C;self.R=GateRing(n);R=self.R;self.claims=[]
  self.ps=[R.plus(R.mul(R.var(i),R.var(i)),R.var(i)) for i in range(n)]+[R.times(*(R.lin(v,b) for v,b in c)) for c in C]
 def claim(self,e,p):
  self.claims.append((tuple(sorted(e.items())),p));return e
 def delta(self,L):return self.R.times(*(self.R.lin(v,b^1) for v,b in L))
 def vp(self,*es):
  z={}
  for e in es:
   for i,a in e.items():z[i]=self.R.plus(z.get(i,0),a)
  return {i:a for i,a in z.items() if a}
 def vm(self,a,e):
  return {i:v for i,b in e.items() if (v:=self.R.mul(a,b))}
 def deriv(self,L,target):
  R=self.R;t=span(L,target);assert t is not None;out={}
  for j,(v,b) in enumerate(L):
   if t>>j&1:
    p=self.delta(L[:j]+L[j+1:]);out=self.vp(out,{i:p for i in range(self.n) if v>>i&1})
  return self.claim(out,R.mul(self.delta(L),R.lin(*target)))
 def local_pair(self,L,ci=None):
  R=self.R
  if span(L,(0,1)) is not None:return self.deriv(L,(0,1))
  assert ci is not None;pref=1;out={}
  for v,b in self.C[ci]:
   out=self.vp(out,self.vm(pref,self.deriv(L,(v,b^1))));pref=R.mul(pref,R.lin(v,b))
  out=self.vp(out,{self.n+ci:self.delta(L)});return self.claim(out,self.delta(L))
D['DAGCert']=DAGCert;D['capture']=capture
def generate(m,b):
 tags.clear();capture.clear();C=D['mixed'](m,b);z=D['fixed'](2*m+5,C);X=capture[0]
 artifact=dict(n=X.n,C=C,nodes=X.R.nodes,generators=X.ps,claims=X.claims,spans=list(tags),result=z)
 payload=json.dumps(artifact,separators=(',',':'),sort_keys=True).encode();return artifact,hashlib.sha256(payload).hexdigest()
def exact(a):
 R=A['Ring'](a['n']);vals=[]
 for op in a['nodes']:
  k,*v=op
  if k=='zero':x=R.zero
  elif k=='one':x=R.one
  elif k=='var':x=R.var(v[0])
  elif k=='add':x=R.plus(*(vals[j] for j in v))
  else:assert k=='mul';x=R.mul(*(vals[j] for j in v))
  vals.append(x)
 for e,p in a['claims']:
  assert R.plus(*(R.mul(vals[a['generators'][i]],vals[q]) for i,q in e))==vals[p]
 return len(a['claims'])
def evaluate(a,x):
 vals=[]
 for op in a['nodes']:
  k,*v=op
  if k=='zero':z=0
  elif k=='one':z=1
  elif k=='var':z=(x>>v[0])&1
  elif k=='add':z=vals[v[0]]^vals[v[1]]
  else:assert k=='mul';z=vals[v[0]]&vals[v[1]]
  vals.append(z)
 for e,p in a['claims']:
  assert D['parity'](sum((vals[a['generators'][i]]&vals[q])<<j for j,(i,q) in enumerate(e)))==vals[p]
 return vals[a['claims'][-1][1]]
for m in (0,1,2):
 for b in (0,1):
  a,h=generate(m,b);assert a['result'][0]==bool(b);print('expanded DAG replay',m,b,len(a['nodes']),exact(a),len(a['spans']),h,flush=True)
for m in (8,32):
 a,h=generate(m,1);z,h2=generate(m,1);assert h==h2 and a==z
 r=D['random'].Random(2173);assert all(evaluate(a,r.getrandbits(a['n']))==1 for _ in range(8))
 print('structural DAG replay',m,a['result'],len(a['nodes']),len(a['claims']),len(a['spans']),h,flush=True)
