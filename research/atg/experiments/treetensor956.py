"""Finite controls for Z956 hard-scope reversals."""
import random
from itertools import product
rng=random.Random(956)
def add(a,b,S):return int(bool(a or b)) if S==-1 else (a+b)%S if S else a+b
def mul(a,b,S):return a*b%S if S>0 else a*b
def tree(a,q,T,B,S):
    m=dict(B)
    for v in range(a-1,0,-1):
        m[v]=[]
        for r in range(q):
            z=0
            for s,t in product(range(q),repeat=2):
                z=add(z,mul(T[v](r,s,t),mul(m[2*v][s],m[2*v+1][t],S),S),S)
            m[v].append(z)
    return m
def mfv(a,g,leaf):
    w=dict(leaf)
    for v in range(a-1,0,-1):w[v]=int((w[2*v] and w[2*v+1]) if g[v] else (w[2*v] or w[2*v+1]))
    return w
def nxt(kind,prev,S):
    if kind[0]=='mul':return mul(prev[kind[1]],prev[kind[2]],S)
    z=0
    for u in kind[1]:z=add(z,prev[u],S)
    return z
def mm(A,B,S):
    z=[[0]*len(B[0]) for _ in A]
    for i,j,k in product(range(len(A)),range(len(B[0])),range(len(B))):
        z[i][j]=add(z[i][j],mul(A[i][k],B[k][j],S),S)
    return z
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def flat(A):return [x for row in A for x in row]
fixed=layered=dag=prefix=0
for S in [-1,2,3,5,0]:
    for a0 in range(1,14):
        a=1<<(a0-1).bit_length()
        g={i:rng.randrange(2) for i in range(1,a0)}
        leaves={i:rng.randrange(2) for i in range(a0,2*a0)}
        expected=mfv(a0,g,leaves)
        ext={v:leaves[next(v//(2**d) for d in range(a.bit_length()+1) if a0<=v//(2**d)<2*a0)] for v in range(a,2*a)}
        T={v:(lambda r,s,t,andgate=g.get(v,1):int(r==((s&t) if andgate else (s|t)))) for v in range(1,a)}
        m=tree(a,2,T,{v:[1-x,x] for v,x in ext.items()},S)
        assert all(m[v]==[1-x,x] for v,x in expected.items()); fixed+=1
    for _ in range(8):
        w=3;d=3;a=2**d;q=w+1
        layers=[]
        for t in range(d):
            layers.append([('mul',rng.randrange(w),rng.randrange(w)) if rng.randrange(2) else ('sum',[j for j in range(w) if rng.randrange(2)]) for j in range(w)])
        vals=[[rng.randrange(2 if S<=0 else S) for _ in range(w)]+[1]]
        for lay in layers:vals.append([nxt(k,vals[-1],S) for k in lay]+[1])
        def ker(lay):
            def f(r,s,t):
                if r==w:return int(s==w and t==w)
                k=lay[r]
                return int((s,t)==(k[1],k[2])) if k[0]=='mul' else int(s in k[1] and t==w)
            return f
        T={v:ker(layers[d-1-(v.bit_length()-1)]) for v in range(1,a)}
        m=tree(a,q,T,{v:vals[0][:] for v in range(a,2*a)},S)
        assert all(m[v]==vals[d-(v.bit_length()-1)] for v in m);layered+=1
    for _ in range(6):
        n=30; z=[0,1]; v=[[1,0],[0,1]]
        for i in range(2,n):
            j,k=rng.randrange(i),rng.randrange(i); op=rng.randrange(2)
            z.append((z[j]&z[k]) if op else (z[j]|z[k]))
            r=[0,0]
            for x,y,o in product(range(2),repeat=3):
                f=int(o==((x&y) if op else (x|y)))
                r[o]=add(r[o],mul(f,mul(v[j][x],v[k][y],S),S),S)
            v.append(r)
            assert r==[1-z[-1],z[-1]]
        dag+=1
    for q in [2,3]:
        n=5;a=8; X=[rng.randrange(2) for _ in range(n)]
        lefts=[[[int(r==(s+x)%q) for s in range(q)] for r in range(q)] for x in X]
        P=eye(q)
        def kern(r,s,t):
            # chronological parent right*left
            i,j=divmod(r,q); u,v=divmod(s,q); x,y=divmod(t,q)
            return int(x==i and y==u and v==j)
        for h in range(n+1):
            B={a+k:flat(lefts[k] if k<h else eye(q)) for k in range(a)}
            m=tree(a,q*q,{v:kern for v in range(1,a)},B,S)
            assert m[1]==flat(P);prefix+=1
            if h<n:P=mm(lefts[h],P,S)
print(f'PASS padded fixed-bond MFV trees={fixed}; variable-bond layered circuit trees={layered}; shared DAG one-hot profiles={dag}; cyclic prefix matrix tensor trees={prefix}')
