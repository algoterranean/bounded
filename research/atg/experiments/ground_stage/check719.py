"""Independent exact unit-repair delta/quotient and forced moment changes."""
import hashlib,json
from collections import deque,defaultdict
from array import array
from pathlib import Path
from solve602 import parse,check
from support711 import quotient,canon,digest
P=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
def main():
    O=P/'r710_fair81';D=P/'g719_target85'
    ro,n,C0=parse(O/'stage.cnf');raw,N,C=parse(D/'stage.cnf')
    S0=read(O/'delta_manifest.json');S=read(D/'delta_manifest.json')
    M=read(D/'manifest.json');review=read(D/'review.json')
    old=read(O/'model.json');new=read(D/'model.json');delta=read(D/'delta_clauses.json')
    assert n==N==8220 and len(C0)==1001220 and len(C)==1001224 and C[:len(C0)]==C0
    assert S['parent_dimacs_sha256']==hashlib.sha256(ro).hexdigest()==old['dimacs_sha256']
    assert S['dimacs_sha256']==hashlib.sha256(raw).hexdigest()==new['dimacs_sha256']
    assert S['variables']==S0['variables'] and S['terms']==S0['terms'] and S['records'][:81]==S0['records']
    assert S['manifest_sha256']==digest(M) and S['review_registry_sha256']==digest(review)
    assert S['records']==[{'id':r['id'],'sha256':digest(r)} for r in M['records']]
    assert S['authentication']=='conditional'
    assert [x['id'] for x in delta]==list(range(1001221,1001225))
    assert [tuple(x['lits']) for x in delta]==C[-4:]==[(1045,),(2830,),(8026,),(8165,)]
    assert all(r['provenance']['kind']=='root' for r in delta)
    a0=old['values'];a=new['values'];check(n,C0,a0);check(n,C,a)
    Q=quotient(a,M,S)
    print(canon({'quotient':Q,'old_model_changed_bits':sum(x!=y for x,y in zip(a,a0)),
                 'literal_clauses_verified':len(C),'conditional':True,'new_units':[1045,2830,8026,8165]}),flush=True)
    # Efficient literal unit propagation. Record actual clause IDs and
    # independently replay every reason below (not a SAT solver oracle).
    occ=defaultdict(list);remaining=array('I');sat=bytearray(len(C));q=deque()
    for j,c in enumerate(C):
        assert len(c)>0
        remaining.append(len(c))
        for l in c:occ[l].append(j)
        if len(c)==1:q.append((c[0],j))
    known=[0]*(n+1);trace=[]
    while q:
        l,j=q.popleft()
        if known[abs(l)]==l:continue
        if known[abs(l)]==-l:raise ValueError('unit conflict in SAT stage')
        # Unit clauses may be queued more than once but actual reason remains unit.
        assert l in C[j] and all(x==l or known[abs(x)]==-x for x in C[j])
        known[abs(l)]=l;trace.append((j+1,l))
        for i in occ[l]:sat[i]=1
        for i in occ[-l]:
            if sat[i]:continue
            remaining[i]-=1
            if remaining[i]==0:raise ValueError('unit conflict in SAT stage')
            if remaining[i]==1:
                p=[x for x in C[i] if known[abs(x)]==0]
                assert len(p)==1;q.append((p[0],i))
    # Independent literal replay with no occurrence counts.
    replay=[0]*(n+1);width=0
    for cid,l in trace:
        assert replay[abs(l)]==0 and l in C[cid-1] and all(x==l or replay[abs(x)]==-x for x in C[cid-1])
        replay[abs(l)]=l;width=max(width,len(C[cid-1]))
    assert replay==known
    for c in C:
        if any(replay[abs(l)]==l for l in c):continue
        assert sum(replay[abs(l)]==0 for l in c)>=2
    assert all(a[abs(l)-1]==(l>0) for _,l in trace)
    changed=[{'clause_id':cid,'literal':l,'old':a0[abs(l)-1]} for cid,l in trace if a0[abs(l)-1]!=(l>0)]
    out={'schema':'g719-literal-unit-repair-v1','binding':{'old_dimacs_sha256':old['dimacs_sha256'],'new_dimacs_sha256':new['dimacs_sha256']},
         'authentication':'conditional','quotient':Q,'unit_reasons':[{'clause_id':cid,'literal':l} for cid,l in trace],
         'max_reason_clause_width':width,'forced_changed_old_moments':changed,
         'full_model_changed_bits':sum(x!=y for x,y in zip(a,a0))}
    (D/'g719_unit_certificate.json').write_text(canon(out)+'\n')
    print(canon({'unit_facts':len(trace),'max_reason_clause_width':width,'forced_changed_old_moments':len(changed),
                 'changed_literals':[x['literal'] for x in changed],
                 'full_model_changed_bits':out['full_model_changed_bits']}),flush=True)
if __name__=='__main__':main()
