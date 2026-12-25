"""Exact two-witness switch face of actual 81→85 conditional CNF."""
from pathlib import Path
import json,hashlib,itertools,collections
from solve602 import parse,check
P=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_text())
def run():
 O=P/'r710_fair81';N=P/'g719_target85'
 old=read(O/'model.json');new=read(N/'model.json')
 a=old['values'];b=new['values']
 raw,n,C=parse(N/'stage.cnf'); ro,n0,C0=parse(O/'stage.cnf')
 assert n==n0==8220 and len(C0)==1001220 and C[:len(C0)]==C0
 assert hashlib.sha256(raw).hexdigest()==new['dimacs_sha256']
 assert hashlib.sha256(ro).hexdigest()==old['dimacs_sha256']
 check(n,C0,a);check(n,C,b)
 meta0=read(O/'delta_manifest.json');meta=read(N/'delta_manifest.json')
 assert meta0['variables']==meta['variables'] and meta0['terms']==meta['terms']
 assert meta['records'][:81]==meta0['records'] and len(meta['records'])==85
 assert meta['authentication']==meta0['authentication']=='conditional'
 D={i+1 for i,(u,v) in enumerate(zip(a,b)) if u!=v}
 residual={}
 for cid,c in enumerate(C,1):
  if any(abs(l) not in D and a[abs(l)-1]==(l>0) for l in c):continue
  r=tuple(sorted(set(l if not a[abs(l)-1] else -l for l in c if abs(l) in D)))
  assert r and not any(-l in r for l in r)
  residual.setdefault(r,[]).append(cid)
 assert len(D)==49
 assert collections.Counter({k:sum(len(ids) for r,ids in residual.items() if len(r)==k) for k in (1,2,3)})=={1:4,2:522,3:45}
 # Reachability induced by old actual binary clauses only; each implication
 # is independently backed by its exact original clause ID (stationary bits fixed).
 edge={u:{u} for u in D}
 arcs=[]
 for r,ids in residual.items():
  if len(r)==2 and r[0]<0<r[1]:
   assert max(ids)<=len(C0)
   edge[-r[0]].add(r[1]);arcs.append([-r[0],r[1],ids])
 for v in sorted(D):
  for u in D:
   if v in edge[u]:edge[u]|=edge[v]
 blocks=sorted({tuple(sorted(v for v in D if v in edge[u] and u in edge[v])) for u in D},key=lambda x:(-len(x),x))
 assert list(map(len,blocks))==[15,15,14,1,1,1,1,1]
 assert set().union(*map(set,blocks))==D
 mp={v:i+1 for i,block in enumerate(blocks) for v in block}
 red={}
 for r,ids in residual.items():
  x=tuple(sorted(set(mp[abs(l)]*(1 if l>0 else -1) for l in r)))
  if any(-l in x for l in x):continue
  red.setdefault(x,[]).extend(ids)
 old_red={r for r,ids in red.items() if min(ids)<=len(C0)}
 new_red=set(red);assert len(old_red)==6 and len(new_red)==10
 def ok(q,rs):return all(any(q[abs(l)-1]==(l>0) for l in r) for r in rs)
 allrows=list(itertools.product((False,True),repeat=8))
 oldrows=[q for q in allrows if ok(q,old_red)]
 newrows=[q for q in allrows if ok(q,new_red)]
 assert len(oldrows)==72 and newrows==[(True,)*8]
 # Verify every actual original literal clause simultaneously against
 # all72 assignments. A word across rows is the finite support tensor
 # coordinate, not a synthetic solver certificate.
 full=(1<<len(oldrows))-1
 masks={}
 for v in range(1,n+1):
  if v not in D:masks[v]=full if a[v-1] else 0
  else:
   masks[v]=sum(int(a[v-1]^q[mp[v]-1])<<i for i,q in enumerate(oldrows))
 survivors=full
 for cid,c in enumerate(C,1):
  sat=0
  for l in c:sat|=masks[l] if l>0 else full^masks[-l]
  if cid<=len(C0):assert sat==full
  else:survivors&=sat
 assert survivors==1<<oldrows.index(newrows[0])
 # Distances give exact blockwise repair costs *within this fixed face*.
 d=collections.Counter(sum(len(block) for bit,block in zip(q,blocks) if not bit) for q in oldrows)
 out={'schema':'g727-actual-switch-face-v1','authentication':'conditional',
      'old_dimacs_sha256':old['dimacs_sha256'],'new_dimacs_sha256':new['dimacs_sha256'],
      'common_bits':n-len(D),'differing_bits':sorted(D),'blocks':blocks,'binary_implication_arcs':arcs,
      'residuals':[{'lits':r,'original_ids':ids} for r,ids in sorted(residual.items())],
      'quotient_clauses':[{'lits':r,'original_ids':ids} for r,ids in sorted(red.items())],
      'old_support_rows':oldrows,'new_support_rows':newrows,'repair_hamming_histogram':dict(sorted(d.items()))}
 (N/'g727_switch_face.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(json.dumps({k:out[k] for k in ['common_bits','blocks','quotient_clauses','repair_hamming_histogram']},separators=(',',':')))
 print('G727 exact full literal batch verification:',len(C0),'old clauses ×',len(oldrows),'rows;',len(C)-len(C0),'new roots; survivors',survivors.bit_count())
if __name__=='__main__':run()
