"""Finite runtime-parameter, seed, compatibility, and register-layout controls for G383."""
import random,itertools,math,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,parse as native_parse,V
from gate375 import block,parse as parse_gate,truth
rng=random.Random(383)

def parse_actual(raw):
    f,m=native_parse(raw);f=list(map(tuple,f))
    k=0
    while k<len(f) and f[k]==(k+1,-(k+1)):k+=1
    if not 1<=k<=((len(raw)+2).bit_length()-1)//2:return None
    acquired=parse_gate(f,k)
    return (k,*acquired) if acquired is not None else None

def seeds(k):
    # Variable-width seed increment, little endian, no counter width in compiled control.
    bits=[0]*k
    while True:
        yield tuple(bits)
        i=0
        while i<k and bits[i]:
            bits[i]=0;i+=1
        if i==k:return
        bits[i]=1

def solve(raw,prefix):
    acquired=parse_actual(raw)
    if acquired is None:return set()
    k,gates,suffix=acquired
    out=set()
    for t in seeds(k):
        x=list(t)
        for op,u,v,z in gates:
            assert z==len(x)+1
            x.append((x[u-1]&x[v-1]) if op=='and' else (x[u-1]^x[v-1]))
        if truth(suffix,x) and tuple(x[:len(prefix)])==tuple(prefix):
            witness="".join(map(str,x))
            assert V(raw,witness)
            out.add(tuple(x))
    return out

controls=0
for _ in range(400):
    k=rng.randrange(1,5);m=rng.randrange(k,k+6)
    F=[(i,-i) for i in range(1,k+1)]
    for z in range(k+1,m+1):
        F.extend(block(rng.choice(('and','xor')),rng.randrange(1,z),rng.randrange(1,z),z))
    F.append((-1,1))
    for _j in range(rng.randrange(8)):
        F.append(tuple(rng.choice((-1,1))*rng.randrange(1,m+1) for _i in range(rng.randrange(1,5))))
    # Pad by tautologies if necessary to meet the runtime dimension bound.
    while (len(cnf(F))+2).bit_length()-1<2*k:F.append((1,-1))
    raw=cnf(F)
    p=tuple(rng.randrange(2) for _j in range(rng.randrange(m+2)))
    actual={x for x in itertools.product((0,1),repeat=m) if truth(F,x) and x[:len(p)]==p}
    assert solve(raw,p)==actual
    assert len(set(seeds(k)))==2**k
    assert parse_actual(cnf(F+[(m+1,)])) is None
    controls+=1
# Paired physical register markers: all separators actually blank, all pairs nonblank.
def mark_copy(A,B):
    # A and B are distinct fixed-length encoded blocks; mark bits are zero initially.
    a=[list((0,x)) for x in A];b=[list((0,x)) for x in B]
    comparisons=[]
    while True:
        i=next((i for i,x in enumerate(a) if x[0]==0),None)
        j=next((j for j,x in enumerate(b) if x[0]==0),None)
        if i is None or j is None:
            assert i is None and j is None;break
        a[i][0]=1;comparisons.append(a[i][1]==b[j][1])
        b[j]=[1,a[i][1]]
    for row in (a,b):
        for pair in row: pair[0]=0
    assert [x[1] for x in b]==list(A)
    assert all(comparisons)==(list(A)==list(B))
for width in range(1,40):
    for _ in range(10):
        mark_copy([rng.randrange(2) for _ in range(width)],[rng.randrange(2) for _ in range(width)])
for _ in range(1000):
    P=rng.randrange(1,1000);C=rng.randrange(1,100)
    T=max(2,4*P+16,(72*C)**4)
    x=T+rng.randrange(1,10000)
    assert (2*P+8)*x+C*x**1.5*(1+math.log2(x))**2 <= x*x
print(f"passed {controls} acquired growing-chart raw/compatible controls, 390 register controls and 1000 clock checks")
