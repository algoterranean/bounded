"""Independent finite dual-span controls and actual pinned raw signed-certificate fixtures."""
from pathlib import Path
import importlib.util, sys, random
from itertools import product
src=Path(__file__).resolve().parents[2]/"C1505_C1512"/"A1510"/"closure2sat.py"
sp=importlib.util.spec_from_file_location("r1841_pinned",src)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)

def parity(r,x):return (r&x).bit_count()&1
def dual(rows,n,target):
    piv={}
    for i,(a,b) in enumerate(rows):
        cert=1<<i
        while a:
            j=a.bit_length()-1
            if j not in piv:
                piv[j]=(a,b,cert);break
            r,s,c=piv[j];a^=r;b^=s;cert^=c
        if not a and b:raise ValueError("inconsistent")
    a,b,cert=target,0,0
    while a:
        j=a.bit_length()-1
        if j not in piv:return None
        r,s,c=piv[j];a^=r;b^=s;cert^=c
    re=0;res=0
    for i,(r,s) in enumerate(rows):
        if cert>>i&1:re^=r;res^=s
    assert re==target and res==b
    return b,cert

rng=random.Random(1841)
systems=thresholds=forced=flips=0
for n in range(1,9):
  for _ in range(150):
    truth=rng.randrange(1<<n)
    ar=[rng.randrange(1<<n) for _ in range(rng.randrange(0,n+5))]
    rows=[(r,parity(r,truth)) for r in ar]
    costs=[rng.randrange(6) for _ in range(n)]
    root=rng.randrange(n);target=1<<root
    initial=None;found=None
    for t in range(6):
       cheap=[i for i in range(n) if costs[i]<=t]
       rr=rows+[(1<<i,truth>>i&1) for i in cheap]
       sols=[x for x in range(1<<n) if all(parity(r,x)==b for r,b in rr)]
       bits={x>>root&1 for x in sols}; assert sols and bits
       got=dual(rr,n,target)
       assert (got is not None)==(len(bits)==1)
       if got:
         assert got[0]==truth>>root&1;forced+=1
         if found is None:found=t
       else:
         z=next(z for z in range(1<<n) if z>>root&1 and all(not parity(r,z) for r,b in rr))
         assert truth^z in sols; flips+=1
       thresholds+=1
    assert found is not None
    systems+=1
# Explicit cyclic no-singleton full-rank example, and two free high-cost bits.
for truth in range(8):
    rows=[(r,parity(r,truth)) for r in (7,3,5)]
    assert dual(rows,3,1)[0]==truth&1
for truth in range(16):
    rows=[(7,parity(7,truth)),(14,parity(14,truth))]
    assert dual(rows,4,1) is None
    assert dual(rows+[(8,(truth>>3)&1)],4,1)[0]==truth&1
print('random-systems',systems,'thresholds',thresholds,'forced-cases',forced,'null-directions',flips,'explicit-cyclic/hybrid',24)

def width(cnf):return 1+max((i for c in cnf for i,_ in c),default=-1)
def clause_true(c,x):return any(x[i]==b for i,b in c)
def signed_violation(cnfs,row,rhs):
    """Fixture U: exhaustive assignment -> false-clause table, not a uniform general K verifier.
    Compile genuine positive/negative relational guards + row parity violation to raw CNF.
    """
    n=len(cnfs); nextvar=n; clauses=[]; lift={}; signs=0
    for i,g in enumerate(cnfs):
        raw=A.encode(g);v=width(g); aa=list(product((0,1),repeat=v)); sats=[x for x in aa if A.verify(raw,A.mark(x))]
        off=nextvar;nextvar+=v
        for c in g:
            clauses.append(((i,0),)+tuple((off+j,b) for j,b in c))
        pos=sats[0] if sats else (0,)*v
        if sats:signs|=1<<i
        for j,b in enumerate(pos):lift[off+j]=b
        # Negative certificate: choose an actually falsified clause j for each a.
        for a in aa:
            selectors=[];good=[]
            for j,c in enumerate(g):
                z=nextvar;nextvar+=1;selectors.append((z,1));lift[z]=0
                invalid=clause_true(c,a)
                if invalid:clauses.append(((i,1),(z,0)))
                else:good.append(z)
            clauses.append(((i,1),)+tuple(selectors))
            if not sats:
                assert good
                lift[good[0]]=1
        lift[i]=int(bool(sats))
    # A violated equation admits precisely parity != rhs on its used bits.
    inds=[i for i in range(n) if row>>i&1]
    for vals in product((0,1),repeat=len(inds)):
        if sum(vals)%2==rhs:
            clauses.append(tuple((i,1-b) for i,b in zip(inds,vals)))
    raw=A.encode(tuple(clauses)); w=tuple(lift.get(j,0) for j in range(nextvar))
    return raw,w,signs
raw_checks=actual_witnesses=actual_rejections=raw_bits=0
for n in range(1,6):
  for _ in range(100):
    cnfs=[]
    for i in range(n):
        v=rng.randrange(1,4)
        cs=[tuple((j,rng.randrange(2)) for j in rng.sample(range(v),rng.randrange(v+1))) for _ in range(rng.randrange(1,5))]
        cnfs.append(tuple(cs))
    row=rng.randrange(1<<n)
    raw,w,bits=signed_violation(cnfs,row,0)
    for rhs in (0,1):
        raw,w,truth=signed_violation(cnfs,row,rhs)
        assert truth==bits
        val=A.verify(raw,A.mark(w))
        assert val==(parity(row,truth)!=rhs)
        raw_checks+=1;raw_bits+=len(raw)
        actual_witnesses+=int(val);actual_rejections+=int(not val)
print('raw-signed-violation-fixtures',raw_checks,'genuine-witnesses',actual_witnesses,'true-row-rejections',actual_rejections,'raw-bits',raw_bits)
