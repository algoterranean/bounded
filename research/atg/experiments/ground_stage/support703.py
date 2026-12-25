"""Actual parser694 support tensors; exact conditional Boolean stage only."""
import argparse,hashlib,itertools,json
from collections import Counter
from pathlib import Path
from solve602 import parse,check
HERE=Path(__file__).resolve().parent
STAGE=HERE/'finder694_parser_stage'
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def input_data():
    raw,n,C=parse(STAGE/'stage.cnf');S=json.loads((STAGE/'stage.json').read_text())
    M=json.loads((HERE/'finder694_parser_manifest.json').read_text())
    assert S['authentication']=='conditional'
    assert hashlib.sha256(canonical(M).encode()).hexdigest()==S['manifest_sha256']
    assert len(S['variables'])==n and [x['id'] for x in S['variables']]==list(range(1,n+1))
    assert n==1061 and len(C)==42776 and len(S['clauses'])==len(C)
    for i,(r,c) in enumerate(zip(S['clauses'],C),1):
        assert r['id']==i and tuple(r['lits'])==c and r['provenance']['kind']
    model=json.loads((STAGE/'g703_model.json').read_text())
    assert hashlib.sha256(raw).hexdigest()==model['dimacs_sha256']
    a=model['values'];assert check(n,C,a)==len(C)
    binding={'stage_json_sha256':sha(STAGE/'stage.json'),'stage_dimacs_sha256':sha(STAGE/'stage.cnf'),
             'model_sha256':sha(STAGE/'g703_model.json'),'authentication':S['authentication']}
    return n,C,S,M,a,binding

def binary_normalize(C,a):
    # exact deterministic binary OR normalization, direct signed inputs.
    a=list(a);h=hashlib.sha256();count=0;gates=0;roots=0
    def emit(lits,cid,kind,j):
        nonlocal count
        assert any(a[abs(l)-1]==(l>0) for l in lits)
        h.update((canonical({'lits':lits,'clause_id':cid,'kind':kind,'position':j})+'\n').encode())
        count+=1
    for cid,C0 in enumerate(C,1):
        assert C0
        prev=C0[0]
        for j,l in enumerate(C0[1:],1):
            z=len(a)+1;a.append((a[abs(prev)-1]==(prev>0)) or (a[abs(l)-1]==(l>0)))
            emit([-z,prev,l],cid,'binary_or',j)
            emit([z,-prev],cid,'binary_or',j)
            emit([z,-l],cid,'binary_or',j)
            prev=z;gates+=1
        emit([prev],cid,'original_clause_root',len(C0));roots+=1
    return {'gates':gates,'clauses':count,'roots':roots,'vars':len(a),'provenance_stream_sha256':h.hexdigest(),
            'total_assignment_bits':''.join('1' if b else '0' for b in a)}

def proof_projection(S):
    r=json.loads((HERE/'finder694_parser_rup.json').read_text())
    ids=[x['clause_id'] for x in r['proof']]
    assert ids==[42754,42770,42771,42775,42757,42769,42762,42763,42764,42765,42774,42758,42760]
    byid={c['id']:c for c in S['clauses']}
    C=[byid[i]['lits'] for i in ids];V=sorted({abs(l) for c in C for l in c})
    assert V==[987,999,1010,1020,1051,1054,1055,1056,1057,1058,1059,1060,1061]
    # Retain exact original IDs/literals/provenance. Do not assert the RUP
    # assumption as a genuine root; it is a diagnostic condition only.
    return C,V,ids,r['conclusion_literal']

def subsets(v,K):
    for j in range(min(v,K)+1):
        for U in itertools.combinations(range(v),j):yield sum(1<<i for i in U)
def rows(U):
    u=U
    while True:
        yield u
        if u==0:break
        u=(u-1)&U

def encoded(C,V):
    ix={v:i for i,v in enumerate(V)}
    return [([(1<<ix[abs(l)],l>0) for l in c],sum(1<<ix[x] for x in set(map(abs,c)))) for c in C]
def valid(row,U,C):
    return all(any(bool(row&v)==sign for v,sign in L) for L,Q in C if Q&U==Q)
def init(C,V,K):
    return {U:{a for a in rows(U) if valid(a,U,C)} for U in subsets(len(V),K)}
def links(S):
    return [(U,U^(1<<i)) for U in S for i in range(U.bit_length()) if U>>i&1]
def prune(C,V,K):
    S=init(C,V,K);E=links(S);trace=[];rounds=0
    while True:
        change=False;rounds+=1
        for U,W in E:
            A,B=S[U],S[W]
            newA={a for a in A if a&W in B};newB={a&W for a in newA}
            if newA!=A or newB!=B:
                trace.append([U,W,sorted(A-newA),sorted(B-newB)])
                S[U]=newA;S[W]=newB;change=True
        if any(not r for r in S.values()):return S,trace,rounds,False
        if not change:return S,trace,rounds,True

def check_prune(C,V,K,trace,feasible):
    # Independent rule replay: only remove a row that cannot match the
    # opposite current table under projection. These operations preserve
    # inclusion of every possible coherent support family.
    S=init(C,V,K)
    for U,W,removedA,removedB in trace:
        assert U in S and W in S and W&U==W and (U^W).bit_count()==1
        A,B=S[U],S[W]
        expectA={a for a in A if a&W not in B}
        expectB={b for b in B if not any((a&W)==b for a in A)}
        assert set(removedA)==expectA and len(removedA)==len(expectA)
        assert set(removedB)==expectB and len(removedB)==len(expectB)
        A.difference_update(expectA);B.difference_update(expectB)
    if feasible:
        assert all(S.values())
        for U,W in links(S):assert {x&W for x in S[U]}==S[W]
    else:assert any(not a for a in S.values())
    return S

def main(mode):
    n,C,S,M,a,binding=input_data()
    B=binary_normalize(C,a)
    orig=proof_projection(S);C0,V,ids,target=orig;E=encoded(C0,V)
    targetbit=1<<V.index(target);U=(1<<len(V))-1;K=3
    models=[w for w in rows(U) if valid(w,U,E)]
    assert target==1020 and len(models)==24 and all(w&targetbit for w in models)
    # Exact coherent nonnegative rational marginal numerators, denominator
    # len(models), obtained from all actual projection assignments.
    marginal={u:Counter(w&u for w in models) for u in subsets(len(V),K)}
    edges=links(marginal);assert len(marginal)==378 and len(edges)==1027
    for u,v in edges:
        assert Counter({x:sum(k for r,k in marginal[u].items() if r&v==x) for x in marginal[v]})==marginal[v]
        assert sum(marginal[u].values())==len(models)
    assert all(valid(w,u,E) for u,Cs in marginal.items() for w in Cs)
    Eneg=encoded(C0+[[-target]],V)
    if mode=='solve':
        pos,pt,pr,pf=prune(E,V,K);neg,nt,nr,nf=prune(Eneg,V,K)
        assert pf and not nf and pos[targetbit]=={targetbit}
        out={'schema':'g703-actual-support-v1','binding':binding,'binary_singleton':B,
             'projection':{'original_clause_ids':ids,'variables':V,'conclusion':target,'K':K,
                           'models':models,'denominator':len(models),'marginals':{str(u):dict(r) for u,r in marginal.items()},
                           'positive_rounds':pr,'positive_trace':pt,'positive_feasible':pf,
                           'negative_added_assumption':-target,'negative_rounds':nr,'negative_trace':nt,'negative_feasible':nf}}
        (STAGE/'g703_support.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    else:
        out=json.loads((STAGE/'g703_support.json').read_text());assert out['binding']==binding and out['binary_singleton']==B
        p=out['projection'];assert p['original_clause_ids']==ids and p['variables']==V and p['conclusion']==target and p['K']==K and p['models']==models
        assert p['denominator']==len(models)
        assert {int(u):Counter({int(x):k for x,k in m0.items()}) for u,m0 in p['marginals'].items()}==marginal
        pt=p['positive_trace'];nt=p['negative_trace'];pr=p['positive_rounds'];nr=p['negative_rounds']
    pos=check_prune(E,V,K,pt,True);neg=check_prune(Eneg,V,K,nt,False)
    assert pos[targetbit]=={targetbit}
    assert (pr,len(pt),nr,len(nt))==(5,460,3,569)
    assert (B['vars'],B['gates'],B['clauses'],B['roots'])==(86462,85401,298979,42776)
    print(json.dumps({'mode':mode,'authentication':binding['authentication'],'full_stage_vars':n,'full_stage_clauses':len(C),
                      'normalized_vars':B['vars'],'normalized_gates':B['gates'],'normalized_clauses':B['clauses'],
                      'root_assertions':B['roots'],'projection_clause_count':len(C0),'projection_variables':len(V),
                      'projection_models':len(models),'order':K,'scopes':len(marginal),'marginal_checks':len(edges),
                      'positive_pruning_rounds':pr,'positive_pruning_events':len(pt),'negative_pruning_rounds':nr,
                      'negative_pruning_events':len(nt),'conclusion_forced':target},sort_keys=True))
if __name__=='__main__':
    import sys
    main(sys.argv[1])
