from itertools import product
from random import Random
rng=Random(1533)

def raw(f):
    z=[]
    for cl in f:
        z.extend((0,0,0))
        for j,p in cl:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
        z.extend((0,0,1))
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f
def val(f,w):return all(any(w[j]==p for j,p in cl) for cl in f)
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def vx(v,A,M=None):
    z=[sum(x*A[i][j] for i,x in enumerate(v)) for j in range(len(A[0]))]
    return z if M is None else [x%M for x in z]
def dot(v,c):return sum(x*y for x,y in zip(v,c))
def tt(a,T,c,bits,M=None):
    v=a
    for gates,b in zip(T,bits):v=vx(v,gates[b],M)
    z=dot(v,c)
    return z if M is None else z%M
def kron(A,B):
    return [[A[i][j]*B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]
def kronv(a,b):return [x*y for x in a for y in b]
def sumM(ms):return [[sum(A[i][j] for A in ms) for j in range(len(ms[0][0]))] for i in range(len(ms[0]))]

rawchecks=0
for n in range(1,10):
    F=[[(i,False),(j,False)] for i in range(n) for j in range(i+1,n)]
    # Include explicit end variable marker for actual raw width.
    F += [[(n-1,True),(n-1,False)]]
    assert parse_raw(raw(F))==F
    G=[[[int(j==min(2,i+e)) for j in range(3)] for i in range(3)] for e in range(2)]
    for b in product(range(2),repeat=n):
        assert tt([1,0,0],[G]*n,[1,1,0],b)==int(val(F,b))
        rawchecks+=1
muxchecks=0
for k in range(1,4):
    n=2**k
    F=[[ (n+i, not bool((j>>(k-1-i))&1)) for i in range(k)]+[(j,True)] for j in range(n)]
    assert parse_raw(raw(F))==F
    T=[]
    for i in range(n):
        G=[]
        for e in (0,1):
            A=eye(n+1)
            for u in range(n+1):A[u][i+1]=0
            A[0][i+1]=e
            G.append(A)
        T.append(G)
    for i in range(k):
        G=[]
        for e in (0,1):
            A=eye(n+1)
            for j in range(n):
                if ((j>>(k-1-i))&1)!=e:A[j+1][j+1]=0
            G.append(A)
        T.append(G)
    for b in product(range(2),repeat=n+k):
        assert tt([1]+[0]*n,T,[0]+[1]*n,b)==int(val(F,b))
        muxchecks+=1

# Random actual coefficient functions: product of signed transfer weights
# and an exact parity success source. Coordinate/candidate order interleaved.
pairchecks=searchchecks=conditional=0
for _ in range(100):
    r,k=3,4;types=['z']*r+['b']*k;rng.shuffle(types)
    n=len(types);d=2
    wT=[[[[rng.randrange(-2,3) for j in range(d)] for i in range(d)] for b in range(2)] for t in range(n)]
    # parity success factor: choose b only if its parity odd.
    succ=[]
    for typ in types:
        succ.append([eye(2) if typ=='z' or e==0 else [[0,1],[1,0]] for e in range(2)])
    a=kronv([1,-1],[1,0]);c=kronv([1,2],[0,1])
    T=[[kron(wT[i][e],succ[i][e]) for e in (0,1)] for i in range(n)]
    def f(z,b):
        iz=iter(z);ib=iter(b)
        return tt(a,T,c,[next(iz) if typ=='z' else next(ib) for typ in types])
    allz=list(product(range(2),repeat=r));allb=list(product(range(2),repeat=k))
    h=max(abs(f(z,b)).bit_length() for z in allz for b in allb)
    B=r+2*(h+k)+1;M=2**B
    S=[sum(f(z,b) for b in allb) for z in allz]
    Q=sum(s*s for s in S)
    assert 0<=Q<M
    PA=kronv(a,a);PC=kronv(c,c)
    PT=[];symbols=[]
    for typ,G in zip(types,T):
        ss=[(0,0),(1,1)] if typ=='z' else list(product(range(2),repeat=2))
        symbols.append(ss);PT.append([kron(G[e],G[e2]) for e,e2 in ss])
    # Each paired gate choice is indexed by one of at most four symbols.
    def count(prefix):
        v=PA
        for i,G in enumerate(PT):
            v=vx(v,G[prefix[i]] if i<len(prefix) else sumM(G),M)
        return dot(v,PC)%M
    assert count([])==Q
    pairchecks+=1
    if Q:
        prefix=[]
        while len(prefix)<n:
            i=len(prefix);old=count(prefix)
            opts=[count(prefix+[j]) for j in range(len(PT[i]))]
            assert sum(opts)%M==old
            conditional+=1
            prefix.append(next(j for j,v in enumerate(opts) if v))
        z=[];b=[];bp=[]
        for typ,ss,j in zip(types,symbols,prefix):
            e,e2=ss[j]
            if typ=='z':z.append(e);assert e==e2
            else:b.append(e);bp.append(e2)
        assert count(prefix)==(f(z,b)*f(z,bp))%M!=0
        assert sum(b)%2==1 and sum(bp)%2==1
        searchchecks+=1
# Known cancellation: successful words can cancel and Q then vanishes.
assert sum((1,-1))==0
print(f"PASS {rawchecks} marked dense-clique evaluations; {muxchecks} marked multiplexer transfers; {pairchecks} exact squared contractions; {searchchecks} completed paired decodes; {conditional} modular conditioning identities")
