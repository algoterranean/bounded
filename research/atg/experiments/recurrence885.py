from random import Random
rng=Random(885)

def solve(A,b,p,n):
    rows=[list(x)+[y] for x,y in zip(A,b)]
    piv=[]; i=0
    for j in range(n):
        k=next((k for k in range(i,len(rows)) if rows[k][j]%p),None)
        if k is None: continue
        rows[i],rows[k]=rows[k],rows[i]
        f=pow(rows[i][j],-1,p)
        rows[i]=[(v*f)%p for v in rows[i]]
        for k in range(len(rows)):
            if i==k: continue
            f=rows[k][j]
            rows[k]=[(a-f*c)%p for a,c in zip(rows[k],rows[i])]
        piv.append(j); i+=1
    if any(not any(row[:n]) and row[n] for row in rows): return None
    x=[0]*n
    for k,j in enumerate(piv): x[j]=rows[k][n]
    return x

def learn(seq,R,p):
    q=len(seq[0])
    for a in range(R+1):
        A=[]; b=[]
        for t in range(2*R-a):
            for j in range(q):
                A.append([seq[t+i][j] for i in range(a)])
                b.append(-seq[t+a][j]%p)
        x=solve(A,b,p,a)
        if x is not None: return x+[1]
    raise ValueError("none")

def extend(seed,f,T,p,q):
    s=len(f)-1
    seq=list(seed)
    while len(seq)<T:
        if not s: seq.append([0]*q); continue
        t=len(seq)-s
        seq.append([-sum(f[i]*seq[t+i][j] for i in range(s))%p for j in range(q)])
    return seq

def remainder(f,g,p):
    h=f[:]
    while len(h)>=len(g):
        a=h[-1]; z=len(h)-len(g)
        for i,v in enumerate(g): h[z+i]=(h[z+i]-a*v)%p
        assert h[-1]==0; h.pop()
    return h

def matmul(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]

def mv(A,x,p): return [sum(a*b for a,b in zip(row,x))%p for row in A]
def power_apply(M,T,x,p):
    while T:
        if T&1: x=mv(M,x,p)
        T//=2
        if T: M=matmul(M,M,p)
    return x

checks=0; degdrops=0; zero=0
for p in (2,3,5):
    for _ in range(90):
        s=rng.randrange(1,8); q=rng.randrange(1,4); R=s+rng.randrange(4)
        f=[rng.randrange(p) for i in range(s)]+[1]
        seed=[[rng.randrange(p) for j in range(q)] for i in range(s)]
        if rng.randrange(8)==0: seed=[[0]*q for i in range(s)]
        T=2*R+rng.randrange(0,40)
        seq=extend(seed,f,T,p,q)
        g=learn(seq[:2*R],R,p); a=len(g)-1
        assert not any(remainder(f,g,p))
        assert extend(seq[:a],g,T,p,q)==seq
        degdrops+=a<s
        zero+=a==0
        # Each coordinate separate ordinary companion + sum.
        for j in range(q):
            if not a:
                assert all(row[j]==0 for row in seq); continue
            M=[[0]*(a+1) for _ in range(a+1)]
            for i in range(a-1): M[i][i+1]=1
            M[a-1][:a]=[-x%p for x in g[:a]]
            M[a][0]=M[a][a]=1
            x=power_apply(M,T,[row[j] for row in seq[:a]]+[0],p)
            assert x[-1]==sum(row[j] for row in seq)%p
            y=power_apply(M,T-1,[row[j] for row in seq[:a]]+[0],p)
            assert y[0]==seq[-1][j]; checks+=1
for T in (5,9,17):
    seq=[[0]]*(T-1)+[[1]]
    for a in range(1,T):
        A=[[seq[t+i][0] for i in range(a)] for t in range(T-a)]
        b=[seq[t+a][0] for t in range(T-a)]
        assert solve(A,b,2,a) is None
print(f"PASS 270 common finite recurrences, {checks} coordinate endpoint/sums, {degdrops} degree drops ({zero} zero sequences), 3 finite-Hankel traps")
