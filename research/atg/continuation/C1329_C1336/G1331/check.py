"""Finite rank-one affine and ordinary raw CNF lift/project controls."""
from itertools import product
from random import Random
rng=Random(1331)
def val(f,a):return all(any(a[j]==s for j,s in c) for c in f)
def raw(f):
    out=[]
    for clause in f:
        out.extend((0,0,0))
        for j,s in clause:
            out.extend((0,1,0) if s else (0,1,1));out.extend((1,0,0)*(j+1));out.extend((1,0,1))
        out.extend((0,0,1))
    return out+[1]

def gates(f,v):
    gs=[]
    def add(op,a=0,b=0):
        z=v+1+len(gs);gs.append((op,a,b,z));return z
    one=add('one');zero=add('zero');clauses=[]
    for c in f:
        q=zero
        for j,s in c:
            a=j+1 if s else add('not',j+1)
            q=add('or',q,a)
        clauses.append(q)
    out=one
    for q in clauses:out=add('and',out,q)
    return gs,out,1+v+len(gs)
def vec(x,gs):
    v=[1]+list(x)
    for op,a,b,z in gs:
        assert z==len(v)
        v.append({'zero':lambda:0,'one':lambda:1,'not':lambda:1-v[a],'or':lambda:v[a]|v[b],'and':lambda:v[a]&v[b]}[op]())
    return v

def cnf_builder(gs,out,n):
    clauses=[];defs=[];nextvar=n*n
    idx=lambda a,b:a*n+b
    def tt(inputs,op,target):
        vs=list(dict.fromkeys(inputs+[target]))
        for bits in product((0,1),repeat=len(vs)):
            d=dict(zip(vs,bits))
            if d[target]!=op(*[d[i] for i in inputs]):clauses.append([(j,not d[j]) for j in vs])
    def parity(indices,const=0):
        nonlocal nextvar
        if not indices:assert const==0;return
        a=indices[0]
        for b in indices[1:]:
            z=nextvar;nextvar+=1;defs.append((a,b,z));tt([a,b],lambda x,y:x^y,z);a=z
        clauses.append([(a,bool(const))])
    clauses.append([(idx(0,0),True)])
    for a in range(n):
        for b in range(n):
            parity([idx(a,b),idx(b,a)])
            tt([idx(a,0),idx(0,b)],lambda x,y:x&y,idx(a,b))
    for op,a,b,z in gs:
        j=idx(0,z)
        if op in ('zero','one'):clauses.append([(j,op=='one')])
        elif op=='not':parity([j,idx(0,a)],1)
        elif op=='and':parity([j,idx(a,b)])
        else:parity([j,idx(0,a),idx(0,b),idx(a,b)])
    clauses.append([(idx(0,out),True)])
    return clauses,defs

cases=0;assignment_checks=0;rank_checks=0;cnf_checks=0
for _ in range(40):
    v=rng.randrange(5);f=[[(rng.randrange(v),bool(rng.randrange(2))) for __ in range(rng.randrange(3))] if v else [] for j in range(rng.randrange(4))]
    gs,out,n=gates(f,v);clauses,defs=cnf_builder(gs,out,n)
    assert max(map(len,clauses))<=3
    # raw encoding sanity, including terminal marker; size polynomial by construction.
    rw=raw(clauses);assert rw[-1]==1 and (len(rw)-1)%3==0
    for x in product((0,1),repeat=v):
        u=vec(x,gs);X=[a*b for a in u for b in u];idx=lambda a,b:a*n+b
        assert X[0]==1 and all(X[idx(a,b)]==X[idx(b,a)]==X[idx(a,0)]*X[idx(0,b)] for a in range(n) for b in range(n))
        assert tuple(X[idx(j+1,0)] for j in range(v))==x
        assert u[out]==val(f,x);assignment_checks+=1;rank_checks+=n*n
        ans=X[:]
        for a,b,z in defs:
            assert z==len(ans);ans.append(ans[a]^ans[b])
        assert val(clauses,ans)==val(f,x);cnf_checks+=1
    cases+=1
print(f'raw formula cases={cases}; original witness lift/projection checks={assignment_checks}; rank/symmetry entries checked={rank_checks}; width-three CNF witness equivalence checks={cnf_checks}')
