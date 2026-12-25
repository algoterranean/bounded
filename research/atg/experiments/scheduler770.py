"""D770 finite scheduler fixtures against the exact native Track_A raw grammar/table.
Not a parametric self-code implementation or a proof-extracted term list.
"""
from pathlib import Path
import sys, random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V,table,read_table,run

def fixture_table(labels):
    """Literal trie program; labels F -> real verifying answer or None (reject)."""
    prefixes={''}
    for F in labels:
        prefixes.update(F[:i] for i in range(1,len(F)+1))
    ids={p:i+1 for i,p in enumerate(sorted(prefixes,key=lambda p:(len(p),p)))}
    es={}; next_state=1+len(ids)
    for F,a in sorted(labels.items()):
        if a is not None:
            assert V(F,a)
            for j in range(1,len(a)):
                es[F,j]=next_state;next_state+=1
    q=next_state
    inverse={i:p for p,i in ids.items()}
    einverse={i:key for key,i in es.items()}
    def transition(s,i,a,b):
        # actions write scanned old trits, stationary work heads, actual left sentinel.
        dest=q+1;di=1;x=0
        if s==0:
            if i==0:dest=ids[''];di=2
        elif s in inverse:
            p=inverse[s]
            if i in (1,2):
                child=p+str(i-1)
                if child in ids:dest=ids[child];di=2
            elif i==3 and p in labels and labels[p] is not None:
                w=labels[p]
                if not w:dest=q
                else:
                    x=1+int(w[0]);dest=es[p,1] if len(w)>1 else q
        else:
            F,j=einverse[s];w=labels[F];x=1+int(w[j])
            dest=es[F,j+1] if j+1<len(w) else q
        return dest,a,b,di,1,1,x
    e=table(q,transition)
    assert read_table(e) is not None
    return e

def actual_trace(e,F):
    q,rules=read_table(e)
    tape=[0]+[int(x)+1 for x in F]+[3]
    A={};B={};s=i=j=k=0;out=''
    rows=[(s,i,j,k,(),(),out)]
    for t in range(1,(len(F)+2)**2+1):
        idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
        dest,wa,wb,di,dj,dk,x=rules[idx]
        A[j]=wa;B[k]=wb
        i=min(len(tape)-1,max(0,i+di-1)); j=max(0,j+dj-1); k=max(0,k+dk-1)
        s=dest
        if x:out+=str(x-1)
        rows.append((s,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),out))
        if s>=q:
            assert run(e,F)==(s==q,out,t)
            return (s==q and V(F,out)),t,rows
    raise AssertionError('fixture did not halt')
 
def scheduler(raws,assignment_programs,e,safe_first=True):
    k=len(raws); H={};dictionary={};order=[];deadlocks=[]
    def closure():
        for j,F in enumerate(raws):
            if F in dictionary:H[j]=dictionary[F]
    def assignments():
        return {j:val for j,p in enumerate(assignment_programs) if (val:=p(H)) is not None}
    while True:
        closure()
        if len(H)==k:break
        a=assignments();pending=list(dict.fromkeys(F for F in raws if F not in dictionary))
        safe=[]
        for F in pending:
            yes=any(V(F,w) for w in a.values())
            no=all(raws[j]!=F or (j in a and not V(F,a[j])) for j in range(k))
            if yes or no:safe.append(F)
        if safe_first and safe:F=safe[0]
        else:
            F=raws[min(j for j in range(k) if j not in H)]
            if safe_first:assert not safe;deadlocks.append((F,tuple(pending)))
        pred=any(V(F,w) for w in a.values())
        answer=actual_trace(e,F)
        assert answer[0]==pred,(safe_first,F,pred,answer[:2])
        dictionary[F]=answer;order.append(F)
    a=assignments();assert len(a)==k
    errors=[j for j,F in enumerate(raws) if V(F,a[j]) and not H[j][0]]
    return order,errors,deadlocks
 
F0='';G=cnf([[1]])
assert G=='000010100101001' and V(F0,'') and not V(F0,'1') and V(G,'1')
raws=[F0,G,F0]
aps=[lambda H:'1',lambda H:'1',lambda H: ('' if H[1][0] else '1') if 1 in H else None]
seq=fixture_table({F0:None,G:'1'}); sched=fixture_table({F0:'',G:'1'})
o,b,d=scheduler(raws,aps,seq,safe_first=False);assert o==[F0,G] and b==[2]
o,b,d=scheduler(raws,aps,sched);assert o==[G,F0] and b==[] and d==[]
# Genuine self-loop dependency fixture, intentionally not a valid proof extraction.
selfaps=[lambda H:'1',lambda H: ('' if not H[0][0] else '1') if 0 in H else None]
o,b,d=scheduler([F0,F0],selfaps,fixture_table({F0:None}))
assert o==[F0] and b==[1] and d==[(F0,(F0,))]
# Randomized code-insensitive acyclic class dependencies with real native unary-name grammar.
rng=random.Random(770);cases=40;orders_changed=0;native_runs=0
for _ in range(cases):
    n=rng.randrange(2,7); F=[cnf([[j+1]]) for j in range(n)]
    w=['0'*j+'1' for j in range(n)]
    assert all(V(f,z) for f,z in zip(F,w)) and all(not V(f,'') for f in F)
    early=list(range(n));late=list(range(n));rng.shuffle(early);rng.shuffle(late)
    idx={u:i for i,u in enumerate(early)}
    keys=[F[u] for u in early+late]
    deps=[tuple(idx[v] for v in range(u) if rng.random()<.6) for u in range(n)]
    progs=[lambda H:'' for u in early]
    for u in late:
        ds=deps[u]; witness=w[u]
        progs.append(lambda H,ds=ds,witness=witness: (witness if all(H[j][0] for j in ds) else '') if all(j in H for j in ds) else None)
    e=fixture_table(dict(zip(F,w)))
    o,b,d=scheduler(keys,progs,e)
    assert len(o)==n and not b and not d
    orders_changed += o != [F[u] for u in early]
    native_runs += n
print(f'PASS WTS ready-key native fixture: sequential late error slot 3, reordered G then F0 no error; genuine self-loop deadlock/late repeat; {cases} acyclic cases ({orders_changed} changed original key order), {native_runs} full actual native runs')
