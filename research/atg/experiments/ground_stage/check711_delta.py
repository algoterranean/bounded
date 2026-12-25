"""Independent literal/delta verification for R710's two actual extensions."""
import gzip,json,hashlib
from pathlib import Path
from solve602 import parse,check
from support711 import Read,canon,digest,quotient
P=Path(__file__).resolve().parent
def main():
    raw0,n0,C0=parse(P/'u702_prefix_stage.cnf')
    oldmeta={'records':[],'variables':[]};r=Read(P/'u702_prefix_stage.json.gz')
    for k,v in r.entries():
        if k=='clauses':break
        if k in oldmeta:oldmeta[k].append(v)
    r.f.close()
    assert len(oldmeta['records'])==30 and len(oldmeta['variables'])==n0==3360 and len(C0)==256355
    oldhash=hashlib.sha256(raw0).hexdigest()
    for name,expected in [('r710_target32',(3360,256357,32,2)),('r710_fair81',(8220,1001220,81,744865))]:
        d=P/name;D=json.loads((d/'delta_manifest.json').read_text());M=json.loads((d/'manifest.json').read_text());R=json.loads((d/'review.json').read_text())
        raw,n,C=parse(d/'stage.cnf');A=json.loads((d/'model.json').read_text());sha=hashlib.sha256(raw).hexdigest()
        assert (n,len(C),len(D['records']),D['new_clause_count'])==expected
        assert D['authentication']=='conditional'
        assert C[:len(C0)]==C0 and D['old_clause_count']==len(C0) and D['parent_dimacs_sha256']==oldhash
        assert D['dimacs_sha256']==A['dimacs_sha256']==sha
        assert D['variables'][:n0]==oldmeta['variables'] and D['records'][:30]==oldmeta['records']
        assert [r['id'] for r in D['records']]==[r['id'] for r in M['records']]
        assert [r['sha256'] for r in D['records']]==[digest(r) for r in M['records']]
        assert D['manifest_sha256']==digest(M) and D['review_registry_sha256']==digest(R)
        assert [v['id'] for v in D['variables']]==list(range(1,n+1))
        a=A['values'];check(n,C,a)
        if name=='r710_target32':rows=json.loads((d/'delta_clauses.json').read_text())
        else:
            def stream():
                with gzip.open(d/'delta_clauses.jsonl.gz','rt') as f:
                    for line in f:yield json.loads(line)
            rows=stream()
        count=0
        for count,row in enumerate(rows,1):
            i=len(C0)+count
            assert row['id']==i and tuple(row['lits'])==C[i-1] and row['provenance']['kind']
        assert count==D['new_clause_count']
        q=quotient(a,M,D)
        out={'stage':name,'sha256':sha,'vars':n,'clauses':len(C),'delta_rows_checked':count,'metadata_prefix_stable':True,'quotient':q}
        if name=='r710_target32':
            assert a[1045-1] and a[2830-1] and a[3108-1] and a[3109-1]
            out['repaired_bits']={str(v):a[v-1] for v in (1045,2830,3108,3109)}
        print(canon(out),flush=True)
if __name__=='__main__':main()
