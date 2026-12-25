"""Finite deterministic controls for G375 dynamic chart/gate acquisition."""
import random,itertools,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf, parse as native_parse, V
rng=random.Random(375)
def block(op,u,v,z):
    if op=='and':return [(-u,-v,z),(u,-z),(v,-z)]
    return [(u,v,-z),(u,-v,z),(-u,v,z),(-u,-v,-z)]
def parse(F,k):
    if F[:k]!=[(i,-i) for i in range(1,k+1)]:return None
    p=k; gates=[]
    while p<len(F) and F[p]!=(-1,1):
        c=F[p]
        if len(c)!=3:return None
        if c[0]<0 and c[1]<0 and c[2]>0:op='and'
        elif c[0]>0 and c[1]>0 and c[2]<0:op='xor'
        else:return None
        u,v,z=map(abs,c)
        if z!=k+len(gates)+1 or not (1<=u<z and 1<=v<z):return None
        b=block(op,u,v,z)
        if F[p:p+len(b)]!=b:return None
        gates.append((op,u,v,z));p+=len(b)
    if p==len(F):return None
    suffix=F[p+1:]
    if any(not 1<=abs(l)<=k+len(gates) for c in suffix for l in c):return None
    return gates,suffix
def truth(F,x):
    return all(any(x[abs(l)-1]==int(l>0) for l in c) for c in F)
def solve(F,k):
    acquired=parse(F,k)
    if acquired is None:return set()
    gates,suffix=acquired
    out=set()
    for t in itertools.product((0,1),repeat=k):
        x=list(t)
        for op,u,v,z in gates:
            assert z==len(x)+1
            x.append((x[u-1]&x[v-1]) if op=='and' else (x[u-1]^x[v-1]))
        if truth(suffix,x): out.add(tuple(x))
    return out
checks=0
for _ in range(400):
    k=rng.randrange(1,4);M=rng.randrange(k,k+6)
    F=[(i,-i) for i in range(1,k+1)]
    for z in range(k+1,M+1):
        F.extend(block(rng.choice(('and','xor')),rng.randrange(1,z),rng.randrange(1,z),z))
    F.append((-1,1))
    for j in range(rng.randrange(9)):
        F.append(tuple(rng.choice((-1,1))*rng.randrange(1,M+1) for i in range(rng.randrange(5))))
    assert parse(F,k) is not None
    actual={x for x in itertools.product((0,1),repeat=M) if truth(F,x)}
    raw=cnf(F)
    native_clauses,m=native_parse(raw)
    native_clauses=list(map(tuple,native_clauses))
    assert native_clauses==F and m==M
    assert solve(native_clauses,k)==actual
    for x in actual: assert V(raw,"".join(map(str,x)))
    # No claimed gate region when actual trace is malformed or topological provenance fails.
    assert parse(F+[(M+1,)],k) is None
    assert parse([(1,1)]+F[1:],k) is None
    if M>k:
        assert parse(F[:k]+[(1,1,-(M+2))]+F[k+1:],k) is None
    checks+=1
print(f"passed {checks} dynamic gate-graph source/solution checks and provenance mutations")
