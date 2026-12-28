from itertools import combinations, product
from random import Random

def add(a,b,p): return a^b if p==4 else (a+b)%p
def mul(a,b,p):
    if p!=4: return a*b%p
    c=0
    for _ in range(2):
        if b&1: c^=a
        b>>=1; a<<=1
        if a&4: a^=7
    return c

def rank(M,p):
    M=[list(r) for r in M]; r=0
    for j in range(len(M[0])):
        piv=next((i for i in range(r,len(M)) if M[i][j]),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        inv=next(x for x in range(1,p) if mul(x,M[r][j],p)==1)
        M[r]=[mul(inv,x,p) for x in M[r]]
        for i in range(r+1,len(M)):
            c=M[i][j]; M[i]=[add(x,mul(c if p==4 else -c,y,p),p) for x,y in zip(M[i],M[r])]
        r+=1
        if r==len(M): break
    return r

def cutmatch(E,A):
    edges={(u,v) if u in A else (v,u) for u,v in E if (u in A)!=(v in A)}; hit=[]
    while edges:
        u,v=min(edges); hit.append((u,v)); U={a for a,b in edges if b==v}; V={b for a,b in edges if a==u}
        edges={(a,b) for a,b in edges if a not in U and b not in V}
    return hit

def flatten(E,A,n,l,p,z,mode,sides=()):
    s=1 if l==2 else 2; A=set(A); left=sorted(A | {n+i for i in sides}); right=[i for i in range(n+(s if mode=='selector' else 0)) if i not in left]
    Z=[1]
    for _ in range(l-1): Z.append(mul(Z[-1],z,p))
    ans=[]
    for a in product((0,1),repeat=len(left)):
        row=[]
        for b in product((0,1),repeat=len(right)):
            x=dict(zip(left,a)); x.update(zip(right,b)); e=sum(x[u]*x[v] for u,v in E)%l
            row.append(Z[e] if mode=='phase' else int(sum(x[n+i]<<i for i in range(s))==e))
        ans.append(row)
    return ans

rng=Random(1423); controls=0
for n in range(2,7):
    universe=list(combinations(range(n),2)); graphs=[set(e for j,e in enumerate(universe) if mask>>j&1) for mask in range(1<<len(universe))] if n<=4 else [set(e for e in universe if rng.randrange(2)) for _ in range(16)]
    for E in graphs:
        for A in combinations(range(n),n//2):
            k=len(cutmatch(E,set(A)))
            for l,p,z,base in [(2,3,2,3),(3,4,2,2)]:
                h=rank(flatten(E,A,n,l,p,z,'phase'),p); assert h>=2**k; controls+=1
                for mask in range(2 if l==2 else 4):
                    sides=[i for i in range(1 if l==2 else 2) if mask>>i&1]
                    r=rank(flatten(E,A,n,l,p,z,'selector',sides),base)
                    assert l*r>=h; controls+=1
print(f'{controls} exact finite rank controls passed over GF(2), GF(3), GF(4)')
