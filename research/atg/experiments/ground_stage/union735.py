"""Actual R734 stage87 plus G735 H-root, exact virtual stable delta."""
from pathlib import Path
from encoder597 import canon,digest,validate_registry
from support711 import quotient
from solve602 import parse,check
import hashlib,json
P=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_text())
def main():
 R=P/'r734_stage87';G=P/'g735_target86'
 ds=read(R/'delta_manifest.json');m=read(R/'manifest.json');rg=read(R/'review.json')
 md=read(G/'delta_manifest.json');gm=read(G/'manifest.json');grows=read(G/'delta_clauses.json')
 a=read(R/'model.json');raw,n,C=parse(R/'stage.cnf')
 assert n==8740 and len(C)==1099561 and ds['dimacs_sha256']==a['dimacs_sha256']==hashlib.sha256(raw).hexdigest()
 assert ds['records'][:85]==md['records'][:85] and ds['variables'][:8220]==md['variables'][:8220]
 assert ds['manifest_sha256']==digest(m) and ds['review_registry_sha256']==digest(rg);check(n,C,a['values'])
 g=md['variables'][-1];assert g['kind']=='gate' and g['id']==8221 and g['key'] not in {v['key'] for v in ds['variables']}
 r=gm['records'][-1];assert r['formula']==g['formula']
 m['records'].append(r);rg['entries'].append(read(G/'review.json')['entries'][-1])
 assert validate_registry(m['records'],rg,True)=='conditional'
 d=dict(ds,variables=ds['variables']+[dict(g,id=n+1)],records=ds['records']+[{'id':r['id'],'sha256':digest(r)}])
 delta=[]
 for i,row in enumerate(grows,1):
  newlits=[(n+1)*(1 if l>0 else -1) if abs(l)==8221 else l for l in row['lits']]
  delta.append(dict(row,id=len(C)+i,lits=newlits))
 assert [row['lits'] for row in delta]==[[8741,4],[8741,-54],[-8741,-4,54],[8741]]
 b=list(a['values']);assert b[3] and not b[53];b[53]=True;b.append(True)
 full=C+[tuple(row['lits']) for row in delta];check(n+1,full,b)
 q=quotient(b,m,d);assert q['roots']==88
 outbytes=f'p cnf {n+1} {len(full)}\n'.encode()+raw.split(b'\n',1)[1]+b''.join((' '.join(map(str,[*row['lits'],0]))+'\n').encode() for row in delta)
 cert={'schema':'g735-actual-virtual-union-v1','authentication':'conditional','parent_dimacs_sha256':a['dimacs_sha256'],'union_dimacs_sha256':hashlib.sha256(outbytes).hexdigest(),'parent_manifest_sha256':ds['manifest_sha256'],'union_manifest_sha256':digest(m),'union_review_sha256':digest(rg),'delta_record':r,'delta_variable':d['variables'][-1],'delta_clauses':delta,'old_bit_changes':[54],'quotient':q,'model':{'variables':n+1,'clauses':len(full),'values':b}}
 (R/'g735_union88.json').write_text(canon(cert)+'\n')
 assert cert['union_dimacs_sha256']=='e0e696f2b460bb60ff46c395a1fac6b33e90364426bb5da727b86b3e65ea4c6c'
 print('G735 union actual R734 new terms and H702 root: 88 roots;',n+1,'vars;',len(full),'clauses verified;',q,'SHA256',cert['union_dimacs_sha256'])
if __name__=='__main__':main()
