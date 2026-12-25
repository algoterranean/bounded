#!/usr/bin/env python3
"""Two-block exact symbolic quotient amalgamation, genuine G735 stage86."""
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib,json
from encoder597 import canon,digest
from solve602 import parse,check
P=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
def terms(f):
 d={}
 def walk(t):
  if isinstance(t,dict):
   if 'const'in t or 'fun'in t:d[canon(t)]=t
   for v in t.values():walk(v)
  elif isinstance(t,list):
   for v in t:walk(v)
 walk(f);return d

def evalf(f,eq,rel):
 op=next(iter(f));a=f[op]
 if op=='eq':return eq(*map(canon,a))
 if op=='rel':return rel(f['rel'],tuple(map(canon,f['args'])))
 if 'rel'in f:return rel(f['rel'],tuple(map(canon,f['args'])))
 if op=='bool':return a
 if op=='not':return not evalf(a,eq,rel)
 z=[evalf(x,eq,rel) for x in a]
 return {'and':lambda:all(z),'or':lambda:any(z),'implies':lambda:not z[0] or z[1],'iff':lambda:z[0]==z[1]}[op]()

class UF:
 def __init__(self,keys):self.p={x:x for x in keys}
 def find(self,x):
  while x!=self.p[x]:self.p[x]=self.p[self.p[x]];x=self.p[x]
  return x
 def merge(self,x,y):
  x,y=self.find(x),self.find(y)
  if x==y:return False
  self.p[max(x,y)]=min(x,y);return True

def load(D):
 M=read(D/'manifest.json');A=read(D/'model.json');Dmeta=read(D/'delta_manifest.json');vs=Dmeta['variables'];ts={canon(t):t for t in Dmeta['terms']}
 # Parse model to actual equivalence and relation map.
 u=UF(ts)
 for v,a in zip(vs,A['values']):
  if v['kind']=='equality' and a:u.merge(*map(canon,v['terms']))
 E={k:u.find(k) for k in ts};r={}
 for v,a in zip(vs,A['values']):
  if v['kind']=='equality':assert a==(E[canon(v['terms'][0])]==E[canon(v['terms'][1])])
  elif v['kind']=='relation':
   f=v['formula'];k=f['rel'],tuple(map(canon,f['args']));r[k]=a
 return M,Dmeta,A,E,r

def project(records,global_E,global_r):
 T={k:v for rr in records for k,v in terms(rr['formula']).items()};E={k:global_E[k] for k in T};R={k:v for k,v in global_r.items() if all(x in T for x in k[1])};
 def eq(x,y):return E[x]==E[y]
 def rel(s,args):return R[s,args]
 assert all(evalf(r['formula'],eq,rel) for r in records)
 # local class names are global representatives in input only; no shared label is used by amalgamation
 F={}
 for k,t in T.items():
  if 'fun' not in t:continue
  key=t['fun'],tuple(E[canon(a)] for a in t['args'])
  if key in F:assert F[key]==E[k]
  F[key]=E[k]
 LR={}
 for (s,args),v in R.items():
  key=s,tuple(E[a] for a in args)
  if key in LR:assert LR[key]==v
  LR[key]=v
 return T,E,F,LR

def glue(A,B):
 TA,EA,FA,RA=A;TB,EB,FB,RB=B
 left,right={},{};reasons=[]
 def match(a,b,why):
  if a in left and left[a]!=b:return False,dict(kind='left-double',old=left[a],new=b,witness=a,why=why)
  if b in right and right[b]!=a:return False,dict(kind='right-double',old=right[b],new=a,witness=b,why=why)
  if a in left:return False,None
  left[a]=b;right[b]=a;reasons.append([a,b,why]);return True,None
 for x in sorted(set(TA)&set(TB)):
  _,err=match(EA[x],EB[x],dict(term=x))
  if err:return None,dict(error=err,reasons=reasons)
 initial=len(left);rounds=0
 while True:
  rounds+=1;changed=False
  for (s,args),a in sorted(FA.items()):
   if not all(x in left for x in args):continue
   key=s,tuple(left[x] for x in args)
   if key not in FB:continue
   ch,err=match(a,FB[key],dict(function=s,left_args=args,right_args=key[1]));changed|=ch
   if err:return None,dict(error=err,reasons=reasons)
  if not changed:break
 for (s,args),val in RA.items():
  if not all(x in left for x in args):continue
  key=s,tuple(left[x] for x in args)
  if key in RB and RB[key]!=val:return None,dict(error=dict(kind='relation-conflict',relation=s,left_args=args,right_args=key[1]),reasons=reasons)
 # Preserve separate classes except for required matches. Tags are essential; never match same input representative strings automatically.
 G={k:(0,a) for k,a in EA.items()}
 for k,b in EB.items():
  z=(0,right[b]) if b in right else (1,b)
  if k in G:assert G[k]==z
  G[k]=z
 R={}
 for side,(e,rs) in enumerate(((EA,RA),(EB,RB))):
  for (s,args),v in rs.items():
   key=s,tuple((0,a) if side==0 else ((0,right[a]) if a in right else (1,a)) for a in args)
   if key in R:assert R[key]==v
   R[key]=v
 return (G,R),dict(initial_matches=initial,derived_matches=len(left)-initial,rounds=rounds,reasons=reasons)

def main():
 D=P/'g735_target86';M,meta,A,E,R=load(D);recs=M['records'];assert len(recs)==86
 raw,n,C=parse(D/'stage.cnf');assert hashlib.sha256(raw).hexdigest()==A['dimacs_sha256'];assert check(n,C,A['values'])==len(C)
 results=[]
 for cut in range(1,len(recs)):
  L=project(recs[:cut],E,R);Rr=project(recs[cut:],E,R)
  z,cert=glue(L,Rr);assert z is not None
  G,RR=z
  changed=sum((G[canon(v['terms'][0])]==G[canon(v['terms'][1])])!=a for v,a in zip(meta['variables'],A['values']) if v['kind']=='equality')
  results.append((changed,cert['derived_matches'],-cut,cut,L,Rr,z,cert))
 # choose most optional cross equality loss (secondary objective most derived matches)
 result=max(results,key=lambda x:x[:3]);changed,dm,_,cut,L,Rr,(G,RR),cert=result
 assert all(k in G for k in E)
 def eq(x,y):return G[x]==G[y]
 def rel(s,args):return RR.get((s,tuple(G[x] for x in args)),False)
 vals=[]
 for v in meta['variables']:
  if v['kind']=='equality':val=eq(*map(canon,v['terms']))
  else:val=evalf(v['formula'],eq,rel)
  vals.append(val)
 assert check(n,C,vals)==len(C);assert all(evalf(r['formula'],eq,rel) for r in recs)
 # Local-state preservation from glued global quotient, independent of relation/gate constraints as checked above.
 for T,e,F,r in (L,Rr):
  assert len(set(e.values()))==len(set(G[k] for k in T));assert all((e[x]==e[y])==eq(x,y) for x,y in combinations_with_replacement(T,2))
 stats=dict(cut=cut,left_roots=cut,right_roots=len(recs)-cut,left_terms=len(L[0]),right_terms=len(Rr[0]),shared_terms=len(set(L[0])&set(Rr[0])),left_classes=len(set(L[1].values())),right_classes=len(set(Rr[1].values())),glued_classes=len(set(G.values())),original_classes=len(set(E.values())),initial_matches=cert['initial_matches'],derived_matches=dm,rounds=cert['rounds'],optional_cross_equality_losses=changed,changed_ids=[i+1 for i,(a,b) in enumerate(zip(A['values'],vals)) if a!=b],verified_clauses=len(C),dimacs_sha256=A['dimacs_sha256'],all_contiguous_cuts_compatible=len(results))
 assert all(meta['variables'][i-1]['kind']=='equality' and A['values'][i-1] and not vals[i-1] for i in stats['changed_ids'])
 # Find a cut with genuinely derived pair matches, if any, then check its complete global CNF independently too.
 aux=max(results,key=lambda x:x[1]);stats['largest_derived_matches_cut']=aux[3];stats['largest_derived_matches']=aux[1]
 _,_,_,ac,AL,AR,(AG,ARr),acert=aux
 def aeq(x,y):return AG[x]==AG[y]
 def arel(s,args):return ARr.get((s,tuple(AG[x] for x in args)),False)
 av=[aeq(*map(canon,v['terms'])) if v['kind']=='equality' else evalf(v['formula'],aeq,arel) for v in meta['variables']];assert check(n,C,av)==len(C)
 # Mixed old85/new86 states: actual incompatible local projections, not UNSAT of source stage.
 Old=P/'g719_target85';OM,Om,OA,OE,OR=load(Old);oraw,on,oc=parse(Old/'stage.cnf');assert hashlib.sha256(oraw).hexdigest()==OA['dimacs_sha256'];assert check(on,oc,OA['values'])==len(oc)
 mixed_cut=10; ML=project(recs[:mixed_cut],OE,OR); MR=project(recs[mixed_cut:],E,R); mz,mc=glue(ML,MR);assert mz is None and mc['error']['kind']=='right-double'
 stats['mixed_cut']=mixed_cut;stats['mixed_local_incompatibility']=mc['error']['kind'];stats['mixed_left_dimacs_sha256']=OA['dimacs_sha256']
 out=dict(schema='G749-exact-finite-amalgam-v1',stats=stats,selected_trace=cert,derived_trace=acert,mixed_trace=mc,model=dict(values=vals,variables=n,clauses=len(C),dimacs_sha256=A['dimacs_sha256']),largest_derived_model=dict(values=av,variables=n,clauses=len(C),dimacs_sha256=A['dimacs_sha256']))
 (P/'g749_amalgam_certificate.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
 print(json.dumps(stats,indent=2))
if __name__=='__main__':main()
