"""Actual old support chart killed by a missing genuine source instance."""
from pathlib import Path
from encoder597 import canon,digest,validate_manifest,validate_registry,load_bases
from formation604 import subst
from incremental710 import Delta
from solve602 import parse,check
import json,hashlib
P=Path(__file__).resolve().parent
O=P/'g719_target85';D=P/'g735_target86'
read=lambda p:json.loads(p.read_text())
def write(p,x):p.write_text(canon(x)+'\n')
def main():
 m=read(O/'manifest.json');rg=read(O/'review.json');s=read(O/'delta_manifest.json');a=read(O/'model.json')
 chart=read(O/'g727_switch_face.json');old=read(P/'r710_fair81/model.json')
 raw,n,C=parse(O/'stage.cnf')
 assert len(C)==1001224 and n==8220 and hashlib.sha256(raw).hexdigest()==s['dimacs_sha256']==a['dimacs_sha256']
 assert chart['new_dimacs_sha256']==a['dimacs_sha256'] and chart['old_dimacs_sha256']==old['dimacs_sha256']
 assert s['manifest_sha256']==digest(m) and s['review_registry_sha256']==digest(rg)
 check(n,C,a['values'])
 base=P/'u702_fair5_source_basis.json';B=read(base)['schemas'];sid='H702.succ_inj';sc=B[sid]
 eq={tuple(sorted(map(canon,v['terms']))):v['id'] for v in s['variables'] if v['kind']=='equality'}
 zero={'const':'0'};one={'fun':'S','args':[zero]};two={'fun':'S','args':[one]}
 half={'fun':'msp','args':[{'const':'c'},one]}
 sig={'x':{'fun':'mul','args':[two,half]},'y':{'fun':'len','args':[half]}}
 f=subst(sc['formula'],sig)
 ids=[eq[tuple(sorted(map(canon,t['eq'])))] for t in f['implies']]
 assert ids==[4,54] and all(canon(r['formula'])!=canon(f) for r in m['records'])
 assert not ({4,54}&set(chart['differing_bits']))
 assert [a['values'][i-1] for i in ids]==[old['values'][i-1] for i in ids]==[True,False]
 r={'id':'G735.succ_inj.4.54','kind':'pv_instance','formula':f,'provenance':{'source':sc['source'],'citation':sc['citation'],'status':'conditional','schema_id':sid,'substitution':sig,'scope':'Exact existing-atom instance of H702 successor injectivity.'}}
 if 'formation_code' in sc:r['provenance']['formation_code']=sc['formation_code']
 validate_manifest({'schema':m['schema'],'records':[r]},load_bases([base]))
 m['records'].append(r);rg['entries'].append({'id':r['id'],'record_sha256':digest(r),'status':'conditional','reviewer':'G735 exact structural grounding; existing H702 source retained','note':'No new PV proof or authentication upgrade.'})
 assert validate_registry(m['records'],rg,True)=='conditional'
 rows=[]
 oldmeta=dict(s,clauses=range(len(C)))
 delta=Delta(m['records'],oldmeta,rows.append)
 delta.old_records=len(s['records']);ts,vs=delta.run()
 assert ts==s['terms'] and vs[:n]==s['variables'] and len(vs)==n+1
 assert [row['lits'] for row in rows]==[[8221,4],[8221,-54],[-8221,-4,54],[8221]]
 fails={}
 for y in (False,True):
  aa={4:True,54:False,8221:y}
  fails[str(y)]=[r['id'] for r in rows if not any(aa[abs(l)]==(l>0) for l in r['lits'])]
 assert fails=={'False':[1001228],'True':[1001227]}
 assert len(chart['old_support_rows'])==72
 D.mkdir(exist_ok=True)
 out=f'p cnf {len(vs)} {len(C)+len(rows)}\n'.encode()+raw.split(b'\n',1)[1]+b''.join((' '.join(map(str,[*row['lits'],0]))+'\n').encode() for row in rows)
 (D/'stage.cnf').write_bytes(out);write(D/'manifest.json',m);write(D/'review.json',rg);write(D/'delta_clauses.json',rows)
 write(D/'delta_manifest.json',{'schema':'R710-E597-incremental-delta-v1','authentication':'conditional','parent_metadata':'g719_target85/delta_manifest.json','parent_dimacs_sha256':a['dimacs_sha256'],'old_clause_count':len(C),'new_clause_count':len(rows),'records':[{'id':r['id'],'sha256':digest(r)} for r in m['records']],'terms':ts,'variables':vs,'manifest_sha256':digest(m),'review_registry_sha256':digest(rg),'dimacs_sha256':hashlib.sha256(out).hexdigest(),'scope':'Exact H702.succ_inj root with existing terms; new gate and root only.'})
 q=[eq[tuple(sorted(map(canon,[{'const':'c'},t])))] for t in ({'fun':'len','args':[{'const':'c'}]},zero,one,two)]
 assert q==[322,324,234,115] and not set(q)&set(chart['differing_bits'])
 assert [a['values'][i-1] for i in q]==[True,False,False,False]
 cert={'schema':'g735-chart-extension-obstruction-v1','authentication':'conditional','source_record':r,'parent_sha256':a['dimacs_sha256'],'new_sha256':hashlib.sha256(out).hexdigest(),'frozen_atom_ids':ids,'frozen_atom_values':[True,False],'prior_chart_rows':72,'extendable_prior_chart_rows':0,'new_gate_id':8221,'gate_choice_failed_clause_ids':fails,'nonstandard_fixed_atoms':dict(zip(map(str,q),[True,False,False,False]))}
 write(D/'g735_obstruction.json',cert)
 assert cert['new_sha256']=='ce08bc758b229248e127e3b341d2a78b3ebc1fe3370a20bcc9d6dcb38e21753f'
 print('G735 exact actual root extension:',len(vs),'vars',len(C)+len(rows),'clauses; old chart 72 rows, 0 lifts; SHA256',cert['new_sha256'])
if __name__=='__main__':main()
