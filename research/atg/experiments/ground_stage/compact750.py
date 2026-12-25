import json,itertools,time,hashlib
from encoder597 import Encoder,canon,digest,C,ZERO,formula,validate_registry
from sat710 import solve
from solve602 import check
from pathlib import Path
def load(p):return json.loads(Path(p).read_text())
def op(f):return 'eq' if 'eq' in f else 'rel' if 'rel' in f else next(iter(f))
class Compact:
 def __init__(self,records):
  self.rs=records; e=Encoder(records);e.remember_term(C);e.remember_term(ZERO)
  for r in records:formula(r['formula']);e.collect(r['formula'])
  self.ts=e.terms;self.rels=e.relations;self.w=max(1,(len(e.terms)-1).bit_length());self.n=0;self.cs=[];self.gates={};self.eqcache={}
  self.labels={k:tuple(self.fresh() for _ in range(self.w)) for k in sorted(self.ts)}
  self.rvs={k:self.fresh() for k in sorted(self.rels)}
  self.true=self.fresh();self.cs.append((self.true,))
  for b in self.labels[canon(ZERO)]:self.cs.append((-b,))
 def fresh(self):self.n+=1;return self.n
 def AND(self,xs):
  xs=tuple(xs)
  if len(xs)==0:return self.true
  if len(xs)==1:return xs[0]
  y=self.fresh();self.cs.extend((-y,x) for x in xs);self.cs.append((y,*(-x for x in xs)));return y
 def IFF(self,a,b):
  if a==b:return self.true
  if a==-b:return -self.true
  y=self.fresh();self.cs.extend([(-y,-a,b),(-y,a,-b),(y,-a,-b),(y,a,b)]);return y
 def EQ(self,a,b):
  a,b=sorted((canon(a),canon(b)))
  if a==b:return self.true
  if (a,b) not in self.eqcache:self.eqcache[a,b]=self.AND(self.IFF(x,y) for x,y in zip(self.labels[a],self.labels[b]))
  return self.eqcache[a,b]
 def F(self,f):
  k=canon(f)
  if k in self.gates:return self.gates[k]
  q=op(f)
  if q=='eq':y=self.EQ(*f[q])
  elif q=='rel':y=self.rvs[k]
  elif q=='bool':y=self.true if f[q] else -self.true
  elif q=='not':y=-self.F(f[q])
  else:
   a=[self.F(g) for g in f[q]]
   if q=='and':y=self.AND(a)
   elif q=='or':y=-self.AND(-x for x in a)
   elif q=='implies':y=-self.AND([a[0],-a[1]])
   elif q=='iff':y=self.IFF(*a)
   else:raise ValueError(q)
  self.gates[k]=y;return y
 def compile(self):
  fg={};rg={}
  for k,t in sorted(self.ts.items()):
   if 'fun'in t:fg.setdefault(t['fun'],[]).append(t)
  for k,t in sorted(self.rels.items()):rg.setdefault(t['rel'],[]).append(t)
  for fs in fg.values():
   for a,b in itertools.combinations(fs,2):
    ant=[-self.EQ(x,y) for x,y in zip(a['args'],b['args'])]
    self.cs.append(tuple(ant+[self.EQ(a,b)]))
  for rs in rg.values():
   for a,b in itertools.combinations(rs,2):
    ant=[-self.EQ(x,y) for x,y in zip(a['args'],b['args'])]
    x,y=self.rvs[canon(a)],self.rvs[canon(b)]
    self.cs.extend((tuple(ant+[-x,y]),tuple(ant+[x,-y])))
  for r in self.rs:self.cs.append((self.F(r['formula']),))
 def validate_quotient(self,A):
  assert len(A)==self.n;assert check(self.n,self.cs,A)==len(self.cs)
  V=lambda l:A[l-1] if l>0 else not A[-l-1]
  labels={k:sum(int(V(x))<<i for i,x in enumerate(bs)) for k,bs in self.labels.items()}
  fs={};rs={}
  for k,t in self.ts.items():
   if 'fun' in t:
    key=t['fun'],tuple(labels[canon(x)] for x in t['args'])
    assert fs.setdefault(key,labels[k])==labels[k]
  for k,t in self.rels.items():
   key=t['rel'],tuple(labels[canon(x)] for x in t['args'])
   assert rs.setdefault(key,V(self.rvs[k]))==V(self.rvs[k])
  def F(t):
   q=op(t)
   if q=='eq':return labels[canon(t[q][0])]==labels[canon(t[q][1])]
   if q=='rel':return rs[t[q],tuple(labels[canon(x)] for x in t['args'])]
   if q=='bool':return t[q]
   if q=='not':return not F(t[q])
   vs=list(map(F,t[q]))
   if q=='and':return all(vs)
   if q=='or':return any(vs)
   if q=='implies':return not vs[0] or vs[1]
   if q=='iff':return vs[0]==vs[1]
   raise ValueError(q)
  for r in self.rs:assert F(r['formula']),r['id']
  return dict(labels=labels,classes=len(set(labels.values())),fn_keys=len(fs),rel_keys=len(rs),roots=len(self.rs))
def check_e597_formula(model,manifest,terms):
    # Model's labels and relation values already independently semantically checked.
    # E597 counts without emitting its O(T^3) transitivity triples.
    fg={};rg={}
    for k,t in terms.ts.items():
        if 'fun' in t:fg[t['fun']]=fg.get(t['fun'],0)+1
    for k,t in terms.rels.items():rg[t['rel']]=rg.get(t['rel'],0)+1
    nt=len(terms.ts); eqcount=nt*(nt+1)//2
    e=Encoder(manifest['records'])
    for r in manifest['records']:e.gate(r['formula']);e.clause([e.gate(r['formula'])],'root',record_id=r['id'])
    n=eqcount+len(terms.rels)+sum(v['kind']=='gate' for v in e.variables.values())
    c=nt+3*nt*(nt-1)*(nt-2)//6+sum(v*(v-1)//2 for v in fg.values())+sum(v*(v-1) for v in rg.values())+len(e.clauses)
    return n,c
def anchor_old(q,oldmeta,oldvals):
    # Exact old quotient, not evaluations in standard N.
    ts={canon(t) for t in oldmeta['terms']};parent={x:x for x in ts}
    def find(x):
        while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
        return x
    for v in oldmeta['variables']:
        if v['kind']=='equality' and oldvals[v['id']-1]:
            x,y=map(canon,v['terms']);parent[find(x)]=find(y)
    reps=sorted({find(k) for k in ts}); reps.remove(find(canon(ZERO))); reps.insert(0,find(canon(ZERO)))
    idx={k:i for i,k in enumerate(reps)}
    labels={k:idx[find(k)] for k in ts}
    for v in oldmeta['variables']:
        val=oldvals[v['id']-1]
        if v['kind']=='equality':
            x,y=map(canon,v['terms']);assert (labels[x]==labels[y])==val
        elif v['kind']=='relation':
            p=q.rvs[canon(v['formula'])];q.cs.append((p if val else -p,))
    for k,x in sorted(labels.items()):
        for j,b in enumerate(q.labels[k]):q.cs.append((b if (x>>j)&1 else -b,))
    return len(reps)
def save(d,p,a,r,M,oldclasses=None):
    o=Path(__file__).resolve().parent/'r750_compact'
    o.mkdir(exist_ok=True)
    data={'schema':'R750-compact-quotient-v1','authentication':'conditional','manifest_sha256':digest(M),'variables':p.n,'clauses':len(p.cs),'label_width':p.w,'equality_comparisons':len(p.eqcache),'oldclasses':oldclasses,'labels':r['labels'],'values':a,'relations':{k:a[i-1] for k,i in p.rvs.items()},'summary':{k:v for k,v in r.items() if k!='labels'},'dimacs_sha256':hashlib.sha256((f'p cnf {p.n} {len(p.cs)}\n'+''.join(' '.join(map(str,(*row,0)))+'\n' for row in p.cs)).encode()).hexdigest()}
    (o/(d+'.json')).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    return data['dimacs_sha256']
if __name__=='__main__':
 for d in ['r734_stage88','r734_stage89_symbolic']:
  M=load(d+'/manifest.json');R=load(d+'/review.json');assert validate_registry(M['records'],R,True)=='conditional'
  t=time.time();p=Compact(M['records']);p.compile()
  print(d,len(p.ts),p.w,p.n,len(p.cs),len(p.eqcache),digest(M),'E597 exact counts',check_e597_formula(None,M,p),flush=True)
  a=solve(p.n,p.cs);assert a is not None
  r=p.validate_quotient(a);print('PASS',{k:v for k,v in r.items() if k!='labels'},'secs',round(time.time()-t,3),'hash',save(d,p,a,r,M),flush=True)
  if d.endswith('89_symbolic'):
   om=load('r734_stage88/delta_manifest.json');oa=load('r734_stage88/model.json')
   assert om['records']==[dict(id=x['id'],sha256=digest(x)) for x in M['records'][:-1]]
   n=anchor_old(p,om,oa['values'])
   a=solve(p.n,p.cs);assert a is not None
   r=p.validate_quotient(a)
   print('ANCHORED PASS old classes',n,'new',{k:v for k,v in r.items() if k!='labels'},'new dims',p.n,len(p.cs),'hash',save(d+'_anchored',p,a,r,M,n),flush=True)
