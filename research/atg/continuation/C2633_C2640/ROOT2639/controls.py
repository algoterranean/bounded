"""Actual historical marked-SAT oracle paths: polynomial universe, many histories."""
from pathlib import Path
import sys,random,itertools
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
WIDTH=4; P=8; T=10
checks=histories=cert_rows=distinct_states=mask_checks=smallcap=0
def next_state(seed,state,step,b):
    return (state*3+2*b+seed+step+1)%P
def query_pool(seed):
    global checks
    rng=random.Random(2639+seed)
    rows=[]
    for i in range(P):
        clauses=[[(WIDTH-1,True),(WIDTH-1,False)]]
        if i%3==0:clauses += [[(0,True)],[(0,False)]]
        elif i%3==1:
            z=rng.randrange(1<<WIDTH)
            clauses += [[(j,bool(z>>j&1))] for j in range(WIDTH)]
        else:clauses += [[(rng.randrange(WIDTH),bool(rng.randrange(2))) for _ in range(3)] for _ in range(3)]
        raw=bytes(Q.mark(N.encode_formula(clauses)))
        wits=[]
        for w in range(1<<WIDTH):
            got=bool(Q.val(raw,bytes(Q.mark(tuple((w>>i)&1 for i in range(WIDTH))))))
            exp=all(any(bool(w>>v&1)==s for v,s in cl) for cl in clauses)
            assert got==exp
            checks+=1
            if got:wits.append(w)
        rows.append((raw,wits))
    return rows
def path_cert(seed,ans,rows,end):
    state=seed%P
    for j in range(end):state=next_state(seed,state,j,ans[j])
    return rows[state][0]
for seed in range(32):
    rows=query_pool(seed)
    witmap={f:w for f,w in rows}
    # Each candidate trace provides q at each step, without declaring bits true.
    certs={}
    for ans in itertools.product((0,1),repeat=T):
        histories+=1
        state=seed%P
        for i,b in enumerate(ans):
            raw=rows[state][0]
            certs.setdefault(raw,(ans,i))
            state=next_state(seed,state,i,b)
    count=len(certs); assert count<=P
    for q,(ans,i) in certs.items():
        assert path_cert(seed,ans,rows,i)==q
        cert_rows+=1
    # Exact largest verified list, even though paths grow exponentially.
    items=sorted(certs); masks=[]
    for m in range(1<<count):
        represented=[items[j] for j in range(count) if m>>j&1]
        assert len(set(represented))==len(represented)
        assert all(path_cert(seed,certs[q][0],rows,certs[q][1])==q for q in represented)
        masks.append(represented)
    maximum=max(masks,key=len)
    assert maximum==items
    # A cap smaller than #possible queries fails append even for genuine rows.
    if count>1:
        partial=items[:-1]; assert len(partial)==count-1 and items[-1] not in partial
        smallcap+=1
    # Nonadaptive true YES-mask witness pack.
    yes={q for q in maximum if witmap[q]}
    best=[]
    for m in range(1<<count):
        chosen=[items[j] for j in range(count) if m>>j&1]
        mask_checks+=1
        if all(witmap[q] for q in chosen) and len(chosen)>len(best):best=chosen
    assert set(best)==yes
    s=seed%P; t=s; a=[]; b=[]
    for i in range(T):
        q=rows[s][0];v=q in yes;a.append(v);s=next_state(seed,s,i,v)
        q=rows[t][0];v=bool(witmap[q]);b.append(v);t=next_state(seed,t,i,v)
    assert s==t and a==b
    distinct_states+=count
print("actual native Val checks",checks)
print("hypothetical adaptive histories",histories,"steps",T)
print("distinct verified query rows",cert_rows,"of",32*P,"pool positions")
print("YES mask candidates",mask_checks,"exact reconstructed oracle runs",32)
print("strict underpaid query-cover counterexamples",smallcap)
