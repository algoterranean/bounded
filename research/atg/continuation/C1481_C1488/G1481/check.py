from itertools import product
from random import Random
from math import log
R=Random(1481);c=[0,0,0,0]
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(x,k):return tuple(a*k for a in x)
def normalize(n,edges,colors,ps,m=20,t=2):
    adj=[[] for _ in range(n)]
    for u,v,j in edges:adj[u].append((v,j));adj[v].append((u,j))
    s=len(ps);z=(0,)*s
    sig={0:1};order=[0]
    for u in order:
        for v,j in adj[u]:
            if v not in sig:sig[v]=-sig[u];order.append(v)
    if sum(sig.values())<0:sig={u:-b for u,b in sig.items()}
    D=sum(sig.values());assert D>0
    Rj=[tuple(D*p**m if j==i else 0 for j in range(s)) for i,p in enumerate(ps)]
    X=tuple(D*p**t for p in ps)
    B={0:z}
    for u in order:
        for v,j in adj[u]:
            if v not in B:B[v]=sub(Rj[j],B[u])
    Btot=tuple(sum(b[j] for b in B.values()) for j in range(s))
    assert all(k%D==0 for k in sub(X,Btot))
    K=tuple(k//D for k in sub(X,Btot))
    W={v:add(B[v],scale(K,sig[v])) if v in B else z for v in range(n)}
    assert tuple(sum(b[j] for b in W.values()) for j in range(s))==X
    for u,v,j in edges:
        assert add(W[u],W[v])==(Rj[j] if u in B else z)
        c[0]+=1
    assert m/(2*s)*sum(log(p) for p in ps)>log(2*sum(X)) # examples chosen below
    return W,X,Rj,set(B)
def run(n,edges,ps,flags,wt):
    W,X,Rj,C=wt;used=set();s=len(ps)
    for j in range(s):
        selected=[]
        for i,(u,v,k) in enumerate(edges):
            if k==j and flags[i] and u not in used and v not in used:
                selected.append((u,v));used.update((u,v))
        T=tuple(sum(W[v][l] for uv in selected for v in uv) for l in range(s))
        cnt=sum(u in C for u,v in selected)
        assert T==scale(Rj[j],cnt)
        c[1]+=1
    assert C-used
    c[2]+=1
for k in range(1,8):
    n=2*k+1;edges=[(i,i+1,i%2) for i in range(n-1)]
    w=normalize(n,edges,2,[2,3])
    flags=product((0,1),repeat=len(edges)) if k<6 else (tuple(R.randrange(2) for _ in edges) for j in range(200))
    for f in flags:run(n,edges,[2,3],f,w)
# Even vertex count, bipartition imbalance; three distinct colors.
edges=[(0,1,0),(0,2,1),(0,3,2)]
w=normalize(4,edges,3,[2,3,5],m=40)
for f in product((0,1),repeat=3):run(4,edges,[2,3,5],f,w)
# Type entropy calibration at multiple color counts, finite numerical support.
for s in range(2,12):
    q=1/(2*s);h=-q*log(q)-(1-q)*log(1-q)+(1-q)*log(s-1)
    assert h<log(s);c[3]+=1
print('signed eligible edge sums, actual first-failure block sums, unknown flag choices, type entropy:',*c)
