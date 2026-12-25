"""Select all available actual term-definition/bound unit roots in fair81.

Exact finite source closure relative to existing named terms/atoms; no theorem
authentication upgrade and no cofinal satisfiability claim.
"""
import json,hashlib
from pathlib import Path
from formation604 import subst
from encoder597 import canon,digest,validate_manifest,validate_registry,load_bases
from solve602 import parse,check
P=Path(__file__).resolve().parent
O=P/'r710_fair81';D=P/'g719_target85'
def read(p):return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
def main():
    S=read(O/'delta_manifest.json');M=read(O/'manifest.json');R=read(O/'review.json')
    A=read(O/'model.json');B=read(P/'u702_fair5_source_basis.json')['schemas']
    raw,n,C=parse(O/'stage.cnf');assert (n,len(C),len(M['records']))==(8220,1001220,81)
    assert hashlib.sha256(raw).hexdigest()==S['dimacs_sha256']==A['dimacs_sha256']
    assert check(n,C,A['values'])==len(C)
    assert S['manifest_sha256']==digest(M) and S['review_registry_sha256']==digest(R)
    assert S['records']==[{'id':r['id'],'sha256':digest(r)} for r in M['records']]
    eq={tuple(sorted(map(canon,v['terms']))):v['id'] for v in S['variables'] if v['kind']=='equality'}
    rel={canon(v['formula']):v['id'] for v in S['variables'] if v['kind']=='relation'}
    names={canon(t) for t in S['terms']};roots={canon(r['formula']) for r in M['records']}
    cands=[];fixedbound=[]
    for t in S['terms']:
        name=t.get('fun',t.get('const'))
        for suffix in ('def','bound'):
            sid=f'J06.formation.{name}.{suffix}';sc=B.get(sid)
            if not sc:continue
            sig=dict(zip(sc['vars'],t.get('args',[])))
            if set(sig)!=set(sc['vars']):continue
            f=subst(sc['formula'],sig)
            if canon(f) in roots:continue
            if suffix=='def':
                lhs,rhs=f['eq']
                if lhs!=t or canon(rhs) not in names:continue
                v=eq[tuple(sorted(map(canon,[lhs,rhs])))]
            else:
                v=rel.get(canon(f))
                if v is None:continue
                fixedbound.append(v)
            cands.append((v,sid,sig,f))
    assert not fixedbound
    assert {v for v,_,_,_ in cands}=={1045,2830,8026,8165} and len(cands)==4
    assert all(not A['values'][v-1] for v,_,_,_ in cands)
    new=[]
    for v,sid,sig,f in sorted(cands):
        sc=B[sid]
        r={'id':'G719.close.'+str(v),'kind':'pv_instance','formula':f,
           'provenance':{'source':sc['source'],'citation':sc['citation'],'status':'conditional',
                         'schema_id':sid,'substitution':sig,'formation_code':sc['formation_code'],
                         'scope':'Exact literal prior-only term definition instance; all terms/equality atom already present.'}}
        M['records'].append(r)
        R['entries'].append({'id':r['id'],'record_sha256':digest(r),'status':'conditional','reviewer':'G719 exact structural grounding; source status retained','note':'Existing equality unit only; no new theorem proof.'})
        prov={'kind':'root','record_id':r['id'],'record_kind':r['kind'],'record_sha256':digest(r)}
        new.append({'id':len(C)+len(new)+1,'key':canon(prov),'lits':[v],'provenance':prov})
    # Validate authentic supporting schema/substitution, not rely on true standard outputs.
    # Old prefix already independently validated; check new exact records against actual full basis.
    validate_manifest({'schema':M['schema'],'records':M['records'][-4:]},load_bases([P/'u702_fair5_source_basis.json']))
    assert validate_registry(M['records'],R,True)=='conditional'
    one={'fun':'S','args':[{'const':'0'}]}
    exclusions={canon(r['formula']) for r in M['records'] if r['kind']=='type_exclusion'}
    calls=[]
    for t in S['terms']:
        if t.get('fun')=='Wshort606' and t['args'][0]=={'const':'c'}:
            f={'not':{'eq':[t,one]}};v=eq[tuple(sorted(map(canon,[t,one])))]
            assert canon(f) in exclusions and not A['values'][v-1];calls.append(t)
    assert len(calls)==8
    out=f'p cnf {n} {len(C)+4}\n'.encode()+raw.split(b'\n',1)[1]+b''.join(f"{r['lits'][0]} 0\n".encode() for r in new)
    D.mkdir(exist_ok=True)
    (D/'stage.cnf').write_bytes(out);write(D/'manifest.json',M);write(D/'review.json',R);write(D/'delta_clauses.json',new)
    write(D/'delta_manifest.json',{'schema':'R710-E597-incremental-delta-v1','authentication':'conditional',
        'parent_metadata':'r710_fair81/delta_manifest.json','parent_dimacs_sha256':hashlib.sha256(raw).hexdigest(),
        'old_clause_count':len(C),'new_clause_count':4,'records':[{'id':r['id'],'sha256':digest(r)} for r in M['records']],
        'terms':S['terms'],'variables':S['variables'],'manifest_sha256':digest(M),'review_registry_sha256':digest(R),
        'dimacs_sha256':hashlib.sha256(out).hexdigest(),'scope':'All four available missing same-universe term composition definition units; no new terms, vars, or gates.'})
    print('selected units',*[r['lits'][0] for r in new], 'new stage',len(M['records']),n,len(C)+4, 'existing bad-type calls',len(calls),flush=True)
if __name__=='__main__':main()
