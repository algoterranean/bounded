"""Actual PC linear-combination check over original literal false-clause polynomials."""
from pathlib import Path
p=Path(__file__).with_name('controls.py')
ns={'__file__':str(p)}
exec(p.read_text().split('A=component(2,3,b=0)')[0],ns)
component=ns['component'];canon=ns['canon'];itertools=ns['itertools']
def add(a,b,p,c=1):
    out=dict(a)
    for m,v in b.items():
        x=(out.get(m,0)+c*v)%p
        if x:out[m]=x
        elif m in out:del out[m]
    return out
def mul(a,b,p):
    out={}
    for m,v in a.items():
        for n,w in b.items():
            # Monomials squarefree throughout local indicator expansion;
            # no multiplying shared variables in this input multilinear row.
            assert not m&n
            out=add(out,{m|n:v*w%p},p)
    return out
def clause_poly(c,p):
    z={0:1}
    for lit in c:
        x=1<<(abs(lit)-1)
        z=mul(z,{0:1,x:p-1} if lit>0 else {x:1},p)
    return z
A=component(2,3,b=0);B=component(3,A[4],b=1)
axioms=0;maxdegree=0;branches=0
for p,groups,rows,cnf,end,b in [A,B]:
    whole={}
    raw=set(cnf)
    for terms,rhs,local in rows:
        lin={0:(-rhs)%p} if rhs else {}
        for i,c in terms:
            for j,v in enumerate(groups[i]):lin=add(lin,{1<<(v-1):c*(2**j)%p},p)
        got={}
        for bits in itertools.product((0,1),repeat=len(local)):
            env=dict(zip(local,bits))
            vals={i:sum(env[q]<<j for j,q in enumerate(groups[i])) for i,_ in terms}
            wt=(sum(c*vals[i] for i,c in terms)-rhs)%p
            if wt:
                cl=canon(-q if z else q for q,z in zip(local,bits))
                assert cl in raw
                pol=clause_poly(cl,p)
                maxdegree=max(maxdegree,max(m.bit_count() for m in pol))
                got=add(got,pol,p,wt);axioms+=1
        assert got==lin
        whole=add(whole,got,p)
    assert whole=={**({0:(-b)%p} if b else {}),1:1,2:1}
    for x,y in itertools.product((0,1),repeat=2):
        r=(x+y-b)%p
        if r:
            val=sum(c*(1 if m==0 else x if m==1 else y) for m,c in whole.items())%p
            assert val*pow(r,-1,p)%p==1
            branches+=1
print(f'{axioms} actual clause-polynomial weighted sums verified as formal multilinear coefficients over F2/F3; max degree {maxdegree}, {branches} restricted constant-one contradictions; both unguarded interface equations obtained.')
