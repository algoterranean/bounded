"""Exact full batch verification of expanded 144-row support and new witness."""
import hashlib,itertools,json
from pathlib import Path
from solve602 import parse,check
from support711 import quotient,canon,digest
P=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_text())
def main():
 O=P/'r710_fair81';M=P/'g719_target85';N=P/'g735_target86'
 a=read(O/'model.json');b=read(M/'model.json');c=read(N/'model.json')
 q=read(M/'g727_switch_face.json');cert=read(N/'g735_obstruction.json')
 raw,n,C=parse(N/'stage.cnf');oldraw,n0,C0=parse(O/'stage.cnf');midraw,n1,C1=parse(M/'stage.cnf')
 assert n==8221 and n0==n1==8220 and C[:len(C1)]==C1 and C1[:len(C0)]==C0
 assert [hashlib.sha256(x).hexdigest() for x in (oldraw,midraw,raw)]==[x['dimacs_sha256'] for x in (a,b,c)]
 assert cert['new_sha256']==c['dimacs_sha256'] and cert['parent_sha256']==b['dimacs_sha256']
 assert q['old_dimacs_sha256']==a['dimacs_sha256'] and q['new_dimacs_sha256']==b['dimacs_sha256']
 # Recreate exact one-bit repaired witness from checked prior model if a
 # backend chooses another model after restoration; full check below.
 if [i+1 for i,(x,y) in enumerate(zip(b['values'],c['values'])) if x!=y]!=[54]:
  c['values']=list(b['values'])+[True];c['values'][53]=True
  check(n,C,c['values']);(N/'model.json').write_text(canon(c)+'\n')
 assert [i+1 for i,(x,y) in enumerate(zip(b['values'],c['values'])) if x!=y]==[54] and c['values'][-1]
 check(n,C,c['values'])
 md=read(N/'delta_manifest.json');man=read(N/'manifest.json');reg=read(N/'review.json')
 assert md['manifest_sha256']==digest(man) and md['review_registry_sha256']==digest(reg) and md['authentication']=='conditional'
 Q=quotient(c['values'],man,md)
 assert Q=={'terms':127,'classes':67,'function_keys':114,'relation_keys':11,'gates':77,'roots':86}
 blocks=q['blocks'];D={v:i for i,block in enumerate(blocks) for v in block}
 assert 54 not in D and not a['values'][53] and not b['values'][53] and c['values'][53]
 rows=list(itertools.product(q['old_support_rows'],(False,True)));assert len(rows)==144
 full=(1<<len(rows))-1;masks={}
 for v in range(1,n+1):
  if v in (54,8221):masks[v]=sum(int(t)<<i for i,(x,t) in enumerate(rows))
  elif v in D:masks[v]=sum(int(a['values'][v-1]^x[D[v]])<<i for i,(x,t) in enumerate(rows))
  else:masks[v]=full if a['values'][v-1] else 0
 survivors85=full;survivors86=full
 for cid,clause in enumerate(C,1):
  sat=0
  for l in clause:sat|=masks[l] if l>0 else full^masks[-l]
  if cid<=len(C0):assert sat==full
  if cid<=len(C1):survivors85&=sat
  survivors86&=sat
 assert survivors85.bit_count()==2 and survivors86.bit_count()==1
 I85=[i for i in range(len(rows)) if survivors85>>i&1];I86=[i for i in range(len(rows)) if survivors86>>i&1]
 assert [rows[i] for i in I85]==[(q['new_support_rows'][0],False),(q['new_support_rows'][0],True)]
 assert [rows[i] for i in I86]==[(q['new_support_rows'][0],True)]
 assert all(bool(masks[v]>>I86[0]&1)==c['values'][v-1] for v in range(1,n+1))
 for i,(x,t) in enumerate(rows):
  assert (all(any(bool(masks[abs(l)]>>i&1)==(l>0) for l in cl) for cl in C[len(C1):]))==t
 out={'schema':'g735-expanded-switch-support-v1','authentication':'conditional','stage_hashes':[x['dimacs_sha256'] for x in (a,b,c)],'repair_atom':54,'gate':8221,'old_support_rows':rows,'stage85_survivor_rows':I85,'stage86_survivor_rows':I86,'stage86_quotient':Q,'full_literal_checks':{'stage81':len(C0),'stage85':len(C1),'stage86':len(C),'batch_rows':len(rows)}}
 (N/'g735_expanded_support.json').write_text(canon(out)+'\n')
 print('G735 exact expanded support literal verification:',len(rows),'rows at81;',len(I85),'at85;',len(I86),'at86;',Q)
if __name__=='__main__':main()
