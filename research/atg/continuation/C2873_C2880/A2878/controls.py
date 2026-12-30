"""Native twin-circuit equivalence proof and finite robust-list prediction."""
from pathlib import Path
from itertools import product
import random,sys
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'C2537_C2544/D2538'),str(B/'C2001_C2008/G2004')]
import native_prefix as R
import ef_signed as E
import packed_q as Q
def raw(rows):
    return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def twin(n):
    # nonlinear common-input DAG with XOR, AND, OR, chaining actual gates.
    left=list(range(1,n+1));right=left.copy()
    gates=[];rows=[];next_=n+1
    for j in range(n):
        a,b=(j,j+1) if j<n-1 else (n-1,0)
        if j>0:a=n+j-1
        op=(lambda x,y:x^y) if j%3==0 else ((lambda x,y:x&y) if j%3==1 else (lambda x,y:x|y))
        zL,zR=next_,next_+1;next_+=2
        local=[]
        for X,z in [(left,zL),(right,zR)]:
            x,y=X[a],X[b]
            for u,v in product((0,1),repeat=2):
                local.append(frozenset((x if not u else -x,y if not v else -y,z if op(u,v) else -z)))
        rows.extend(local);gates.append((a,b,zL,zR,local,op))
        left.append(zL);right.append(zR)
    finalL,finalR=left[-1],right[-1]
    rows.extend([frozenset((finalL,finalR)),frozenset((-finalL,-finalR))])
    db=list(rows);idx={c:i for i,c in enumerate(db)};records=[]
    def add(i,j,p):
        assert p in db[i] and -p in db[j]
        c=(db[i]-{p})|(db[j]-{-p})
        if any(-x in c for x in c):return None
        if c not in idx:
            idx[c]=len(db);db.append(c);records.append(['s',i,j,p,sorted(c)])
        return idx[c]
    eq={}
    for a,b,zL,zR,local,op in gates:
        active=set(idx[c] for c in local)
        for u in (a,b):
            if u in eq:active.update(eq[u])
        for p in sorted({abs(l) for i in active for l in db[i]}-{zL,zR}):
            P=[i for i in active if p in db[i]];N=[i for i in active if -p in db[i]]
            nex={add(i,j,p) for i in P for j in N}-{None}
            active=(active-set(P)-set(N))|nex
        e0,e1=idx[frozenset((-zL,zR))],idx[frozenset((zL,-zR))]
        eq[n+(zL-(n+1))//2]=(e0,e1)
    p0=add(len(rows)-2,eq[n+n-1][0],finalL)
    p1=add(eq[n+n-1][1],len(rows)-1,finalL)
    terminal=add(p0,p1,finalR);assert not db[terminal]
    F=raw(rows);er=R.encode_proof(records,terminal)
    assert R.check_er_native(F,er) and not R.check_er_native(F,er[:-1])
    ef=E.convert(F,er);assert E.check_ef(F,ef) and not E.check_ef(F,ef[:-1])
    controls=0
    for aa in product((0,1),repeat=n):
        vals=dict(zip(range(1,n+1),aa))
        for a,b,zL,zR,local,op in gates:
            vals[zL]=op(vals[left[a]],vals[left[b]])
            vals[zR]=op(vals[right[a]],vals[right[b]])
        full=tuple(vals[i] for i in range(1,next_))
        assert not Q.N.raw_verify(F[:-1],full) # opposite output constraint
        assert Q.N.raw_verify(raw(rows[:-2])[:-1],full)
        controls+=2
    print('native twin',n,'gates each',n,'ER records',len(records),'raw/ER/EF',len(F),len(er),len(ef),'Val',controls)
for n in (2,3,5):twin(n)
rng=random.Random(2878)
checks=0
for m in (1,2,8,32,128):
    for K in (1,2,4,8,17):
        for _ in range(20):
            truth=tuple(rng.randrange(2) for _ in range(m))
            L=[truth]+[tuple(rng.randrange(2) for _ in range(m)) for _ in range(K-1)]
            errors=0;S=L[:]
            for i,b in enumerate(truth):
                pred=sum(w[i] for w in S)*2>=len(S)
                if pred!=b:errors+=1
                S=[w for w in S if w[i]==b];assert truth in S
            assert 2**errors*len(S)<=len(L);checks+=1
print('list-halving controls',checks)
