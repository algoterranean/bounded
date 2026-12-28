from itertools import product
from random import Random
rng=Random(1573)
def bits(n):return list(product((0,1),repeat=n))
def prof(C,w):return tuple(int(any(w[j]==p for j,p in cl))for cl in C)
def coatom(m,i):return tuple(int(j!=i)for j in range(m))
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def val(f,w):return all(prof(f,w))
def truth_cnf(n,P):return [[(j,1-b)for j,b in enumerate(w)]for w in bits(n) if not P(w)]
def descending(T,v,j):
    x=v
    for i in range(len(v)):
        if i!=j and not x[i]:
            y=x[:i]+(1,)+x[i+1:]
            if T[x] and not T[y]:return i,x,y
            x=y
    raise AssertionError
def monotone_except(T,a):
    m=len(next(iter(T)))
    return all(not T[x] or T[x[:i]+(1,)+x[i+1:]]for x in T for i in range(m) if i!=a and not x[i])
raw_lifts=bank_checks=mono_checks=escape_checks=0
for d in range(2,7):
    W=bits(d)
    C=[[(i,1)]for i in range(d)]+[[(i,0)for i in range(d)]]
    m=len(C)
    assert not any(val(C,w)for w in W)
    table=[next(w for w in W if prof(C,w)==coatom(m,i))for i in range(m)]
    bank_checks+=m
    for _ in range(150):
        a=rng.randrange(m)
        # arbitrary monotone positive DNF in other coordinates, separate on a=0/1
        terms=[[tuple(i for i in range(m) if i!=a and rng.randrange(2))for _ in range(rng.randrange(4))]for _ in range(2)]
        T={x:int(any(all(x[i]for i in t)for t in terms[x[a]]))for x in bits(m)}
        assert monotone_except(T,a)
        passw=[w for w in table if T[prof(C,w)]]
        assert bool(passw)==any(T[prof(C,w)]for w in W)
        mono_checks+=1
        # Canonical small CNF of profile predicate, with actual assignment lift.
        # A full Tseitin gate compiler isn't reimplemented here.
        Q=truth_cnf(d,lambda w:T[prof(C,w)])
        assert raw(Q)[-1]==1
        if passw:assert val(Q,passw[0]);raw_lifts+=1
        # arbitrary circuit truth table vanishing on all coatoms, pick real bad profile
        bad=[w for w in W if sum(prof(C,w))<=m-2]
        v=prof(C,rng.choice(bad))
        T={x:int(rng.randrange(2))for x in bits(m)}
        for i in range(m):T[coatom(m,i)]=0
        T[v]=1
        j=v.index(0);a,x,y=descending(T,v,j);b,z,t=descending(T,v,a)
        assert a!=b and T[x]==T[z]==1 and T[y]==T[t]==0
        escape_checks+=1
# Satisfiable bank with all coatom and top profiles (unit clauses).
sat_full=0
for d in range(1,8):
    W=bits(d); C=[[(i,1)]for i in range(d)]
    table=[coatom(d,i)for i in range(d)]+[(1,)*d]
    for _ in range(70):
        a=rng.randrange(d)
        ts=[[tuple(i for i in range(d) if i!=a and rng.randrange(2))for _ in range(rng.randrange(4))]for _ in range(2)]
        T={x:int(any(all(x[i]for i in t)for t in ts[x[a]]))for x in W}
        assert monotone_except(T,a)
        assert any(T[prof(C,w)]for w in table)==any(T[x]for x in W)
        sat_full+=1
print('actual coatom banks',bank_checks,'one-exception tests',mono_checks,'raw YES lifts',raw_lifts,'two-edge escape tests',escape_checks,'optional full tests',sat_full)
