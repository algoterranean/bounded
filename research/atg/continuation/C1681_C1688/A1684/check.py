from itertools import product
from random import Random
rng=Random(1684)
def bits(n): return list(product((0,1),repeat=n))
def val(F,w): return all(any(w[j]==p for j,p in c) for c in F)
def raw(F):
    z=[]
    for c in F:
        z += [0,0,0]
        for j,p in c: z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def evalB(B,s):
    a=list(s)
    for op,x,y in B:
        a.append((a[x]&a[y]) if op=="and" else ((a[x]|a[y]) if op=="or" else 1-a[x]))
    return a
def makeB(m,monotone):
    B=[]
    for i in range(7):
        op=rng.choice(["and","or"] if monotone else ["and","or","not"])
        B.append((op,rng.randrange(m+i),rng.randrange(m+i)))
    return B
def compile(Fs,B,m,n):
    # Selectors then gates then private residual variable blocks.
    k=len(B); out=[]
    for i,F in enumerate(Fs):
        out += [[(i,0)]+[(m+k+i*n+j,p) for j,p in C] for C in F]
    for j,(op,a,b) in enumerate(B):
        z=m+j
        if op=="and": out += [[(z,0),(a,1)],[(z,0),(b,1)],[(z,1),(a,0),(b,0)]]
        elif op=="or": out += [[(z,1),(a,0)],[(z,1),(b,0)],[(z,0),(a,1),(b,1)]]
        else: out += [[(z,0),(a,0)],[(z,1),(a,1)]]
    return out+[[(m+k-1,1)]]
checks=lift=neg=proj=general=0
for monotone in (True,False):
 for m in range(1,7):
  for _ in range(60):
    n=2
    Fs=[[[ (rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(3)) ] for _ in range(3)] for _ in range(m)]
    ws=[next((w for w in bits(n) if val(F,w)),None) for F in Fs]
    c=tuple(int(w is not None) for w in ws)
    B=makeB(m,monotone); F=compile(Fs,B,m,n); assert raw(F)[-1]==1
    supports=[s for s in bits(m) if all(x<=y for x,y in zip(s,c)) and evalB(B,s)[-1]]
    if monotone: assert bool(supports)==bool(evalB(B,c)[-1])
    if supports:
        s=c if monotone else supports[0]
        marked=tuple(evalB(B,s))+tuple(v for j in range(m) for v in (ws[j] if s[j] else (0,0)))
        assert val(F,marked); lift+=1
        for j in range(m):
            if s[j]: assert val(Fs[j],marked[m+len(B)+j*n:m+len(B)+(j+1)*n]); proj+=1
    else:
        assert not any(evalB(B,s)[-1] and all(x<=y for x,y in zip(s,c)) for s in bits(m)); neg+=1
    checks+=1
    # Same general circuit with all-positive residuals, exact support witness
    # iff arbitrary B has an accepting input.
    T=[ [[(0,1),(0,0)]] for j in range(m)]
    G=compile(T,B,m,n)
    for s in bits(m):
        w=tuple(evalB(B,s))+(0,0)*m
        assert val(G,w)==bool(evalB(B,s)[-1]); general+=1
clock=0
for n in range(2,180):
 for k in range(1,15):
    l=n**k
    if l.bit_length()<=n:
        assert l<2**n
        for f in (0,1,2,11):
            assert l<=(f+2)**n; clock+=1
print('actual raw circuits',checks,'verified lifts',lift,'negative support cases',neg,'positive projections',proj,'all-positive circuit rows',general,'clock checks',clock)
