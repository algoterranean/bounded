"""Finite checks for norm-packed CW and zero-sum duplicate extraction."""
from itertools import product
import random
rng=random.Random(1007)
def norm(p,a,b):
    if p==2:return (a*a+a*b+b*b)%2
    nonsq=next(t for t in range(1,p) if t not in {x*x%p for x in range(p)})
    return (a*a-nonsq*b*b)%p
norm_checks=0
for p in (2,3,5,7,11):
    for a,b in product(range(p),repeat=2):
        assert (norm(p,a,b)==0)==(a==b==0)
        norm_checks+=1
def mat(bits,r,k,p):
    N=len(bits);m=(N+1)*r;rows=[];n=(m+1)*k
    for t in range(k):
        base=t*(m+1)
        for a in range(r):
            row={base+1+a:1}
            if a==0:row[base]=-1
            rows.append(row)
        for i,b in enumerate(bits):
            for a in range(r):
                rows.append({base+1+(i+1)*r+a:1,base+1+i*r+(a-b)%r:-1})
    if len(rows)%2:rows.append({n:1});n+=1
    return rows,n
def eval_row(row,x,p):return sum(x[i]*c for i,c in row.items())%p
def truevec(bits,r,scalars,p):
    vals=[]
    for s in scalars:
        vals.append(s);res=0
        for b in [0]+list(bits):
            res=(res+b)%r
            vals.extend(s if a==res else 0 for a in range(r))
    if len(scalars)*(len(bits)+1)*r%2:vals.append(0)
    return vals
random_checks=0;solution_checks=0
for p in (2,3,5):
    for r in (2,3,5):
        for N in range(1,5):
            y=[rng.randrange(2) for _ in range(N)]
            for k in (1,2,3):
                rows,n=mat(y,r,k,p)
                assert n-len(rows)==k and len(rows)%2==0
                for j in range(n):
                    assert sum(j in row for row in rows)<=2
                for x in product(range(p),repeat=k):
                    v=truevec(y,r,x,p);assert len(v)==n
                    assert not any(eval_row(row,v,p) for row in rows)
                    assert not any(norm(p,eval_row(rows[i],v,p),eval_row(rows[i+1],v,p)) for i in range(0,len(rows),2))
                    solution_checks+=1
                for _ in range(10):
                    v=[rng.randrange(p) for _ in range(n)]
                    assert all(norm(p,eval_row(rows[i],v,p),eval_row(rows[i+1],v,p))==0 for i in range(0,len(rows),2))==all(eval_row(row,v,p)==0 for row in rows)
                    random_checks+=1
# Exact duplicate grouping for arbitrary fixed-prime coefficient option.
group_checks=0
for p in (2,3,5,7):
    for _ in range(40):
        vs=[tuple(rng.randrange(p) for z in range(6)) for i in range(8)]
        copies=[[rng.randrange(2) for _ in range(p-1)] for _ in vs]
        c=[sum(b) for b in copies]
        for j in range(6):
            assert sum(v[j]*w for v,bs in zip(vs,copies) for w in bs)%p==sum(v[j]*z for v,z in zip(vs,c))%p
        assert bool(any(c))==bool(any(w for bs in copies for w in bs))
        group_checks+=1
print('PASS',norm_checks,'anisotropic norm table checks;',solution_checks,'genuine constructed solutions;',random_checks,'pure quadric vs row checks;',group_checks,'duplicate grouping checks')
