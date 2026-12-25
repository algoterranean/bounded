"""Finite controls for A312. All vector operations are over F_2."""
import random
from itertools import combinations

def basis(vs):
    b = {}
    for v in vs:
        for k in sorted(b, reverse=True):
            if (v >> k) & 1:
                v ^= b[k]
        if v:
            b[v.bit_length()-1] = v
    return b

def reduce(v,b):
    for k in sorted(b, reverse=True):
        if (v >> k) & 1:
            v ^= b[k]
    return v

def rows(S,E):
    b = basis(E)
    return sorted({w for v in S if (w:=reduce(v,b))})

def good(S,E):
    T = rows(S,E)
    return len(basis(T)) == len(T)

def circuit(T):
    """Track original-row masks through elimination; first dependence is minimal."""
    b = {}
    for i,v0 in enumerate(T):
        v, mask = v0, 1<<i
        for k in sorted(b,reverse=True):
            if (v>>k)&1:
                w,m=b[k]; v^=w; mask^=m
        if v:
            b[v.bit_length()-1] = (v,mask)
        else:
            return [T[j] for j in range(i+1) if mask>>j&1]
    return []

def find(S,r,E=()):
    T=rows(S,E); C=circuit(T)
    if not C:
        return E
    if not r or len(C)>2*r+2:
        return None
    for v in sorted(set(C) | {a^b for a,b in combinations(C,2)}):
        assert v and reduce(v,basis(E))==v
        ans=find(S,r-1,(*E,v))
        if ans is not None:
            return ans
    return None

def exhaustive(S,p,r):
    for j in range(r+1):
        for E in combinations(range(1,1<<p),j):
            if good(S,E): return E
    return None

def dot(a,b):
    return (a&b).bit_count()&1

def lincomb(rows,mask):
    value=0
    for i,v in enumerate(rows):
        if mask>>i&1: value^=v
    return value

def points(a,B):
    return {a^lincomb(B,k) for k in range(1<<len(B))}

def valid(lam,rows,rhs):
    return all(dot(lam,row)==bit for row,bit in zip(rows,rhs))

rng=random.Random(312)
checks=0
for p in range(1,6):
    for _ in range(72):
        S=rng.sample(range(1,1<<p), rng.randrange(0,min(10,(1<<p)-1)+1))
        r=rng.randrange(0,min(2,p)+1)
        e=find(S,r)
        brute=exhaustive(S,p,r)
        assert (e is None)==(brute is None),(S,p,r,e,brute)
        if e is not None:
            assert len(basis(e))<=r and good(S,e)
        checks+=1
# Given example: invariant E works, no rank-one fixed coordinate span does.
S=[1,2,7,4,3]
assert good(S,[3]) and find(S,1) is not None
assert not any(good(S,[1<<i]) for i in range(3))

cut_checks=0
for p in range(1,7):
    for _ in range(150):
        P=rng.sample(range(1,1<<p),rng.randrange(1,min(5,(1<<p)-1)+1))
        solution=rng.randrange(1<<p)
        q=[dot(solution,row) for row in P]
        U=[]
        # Repeatedly acquire an arbitrary chart through points satisfying learned
        # equations. We deliberately allow varying charts and duplicate P rows.
        while True:
            v=[dot(solution,row) for row in U]
            a=rng.choice([lam for lam in range(1<<p) if valid(lam,U,v)])
            kernel=[b for b in range(1<<p) if all(dot(row,b)==0 for row in U)]
            B=rng.sample(kernel,rng.randrange(0,min(3,len(kernel))+1))
            Q=points(a,B)
            assert all(valid(lam,U,v) for lam in Q)
            I=[lam for lam in Q if valid(lam,P,q)]
            if I:
                assert all(valid(lam,P,q) for lam in I)
                break
            # Exhaustively obtain c for small finite tests; production uses
            # Gaussian inconsistency elimination.
            opts=[]
            for c in range(1,1<<len(P)):
                row=lincomb(P,c); rhs=lincomb(q,c)
                if all(dot(row,lam)!=rhs for lam in Q):
                    opts.append((row,rhs))
            assert opts
            row,rhs=rng.choice(opts)
            assert reduce(row,basis(U))!=0
            assert dot(row,solution)==rhs
            U.append(row); cut_checks+=1
            assert len(U)<=len(basis(P))
print(f"A312: {checks} invariant-subspace searches; {cut_checks} certified rank cuts")
