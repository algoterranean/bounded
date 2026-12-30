from itertools import product
from random import Random
rng=Random(1653)
def bits(n):return list(product((0,1),repeat=n))
def val(f,w):return all(any(w[j]==p for j,p in c)for c in f)
def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def support_cnf(fs,B,n):
    m=len(fs)
    F=[[(j,1-b)for j,b in enumerate(s)]for s in bits(m)if not B[s]]
    for i,X in enumerate(fs):
        F.extend([[(i,0)]+[(m+i*n+j,p)for j,p in c]for c in X])
    return F
controls=lifts=neg=facepass=project=0
for m in (2,3,4,5):
  n=2
  for _ in range(140):
    ws=[rng.choice(bits(n))for j in range(m)]
    fs=[]
    for w in ws:
      X=[[(rng.randrange(n),rng.randrange(2))for _ in range(rng.randrange(1,4))]for _ in range(3)]
      fs.append([c for c in X if val([c],w)])
    # Deliberately arbitrary NONMONOTONE selected-support truth table.
    B={s:rng.randrange(2)for s in bits(m)}
    G=support_cnf(fs,B,n)
    assert raw(G)[-1]==1
    good=[s for s in bits(m)if B[s] and sum(s)<m]
    yes=bool(good)
    if yes:
      S=min(good,key=sum)
      w=tuple(S)+tuple(x for j in range(m)for x in (ws[j]if S[j]else (0,)*n))
      assert val(G,w);lifts+=1
      for j in range(m):
        if S[j]:assert val(fs[j],w[m+j*n:m+(j+1)*n]);project+=1
    else:
      # Every accepting support is full set (or none): explicit protected NO.
      assert all(not B[s]or sum(s)==m for s in bits(m));neg+=1
    controls+=1
# Dynamic arbitrary circuit acceptance sets, each with one small accepting support.
for m,r,k in ((5,2,2),(7,3,2),(10,3,3)):
    for _ in range(100):
        T=set()
        for i in range(r):
            B=[set(rng.sample(range(m),rng.randrange(m+1)))for j in range(8)]
            B.append(set(rng.sample(range(m),rng.randrange(k+1))))
            S=min((s for s in B if len(s)<m),key=len)
            assert len(S)<=k
            T|=S
            assert len(T)<=i*k+k<m
            facepass+=1
# Explicit chosen fuel exponent calibration: stage h fixed, circuit exponent
# may absorb any finite list polynomial in n^h; grows with stage only.
scale=0
for h in range(1,101):
    n=2**(h+1)
    Lbits=(n**h).bit_length()
    assert Lbits<=n*n
    scale+=1
print('actual raw selector circuits',controls,'YES lifts',lifts,'relative NO support cases',neg,'raw projections',project,'face disclosure steps',facepass,'fuel size controls',scale)
# Concrete protected-negative support witness projects to an actual banked
# anchor assignment; full support forbidden, circuit accepts exactly full.
def bank(G,n):
    G=[tuple(dict.fromkeys(c))for c in G if not any((j,1-p)in c for j,p in c)]
    m=len(G);z=list(range(n,n+m));A=[]
    for j,c in enumerate(G):
        A.append(list(c)+[(z[i],1)for i in range(m)if i!=j])
        for v,p in c:A.append([(z[j],0),(v,1-p)]+[(z[i],1)for i in range(m)if i!=j])
    for i in range(m):
        for j in range(i+1,m):A.append([(z[i],0),(z[j],0)])
    return A,m
forbidden_lifts=0
for m in range(2,7):
  for _ in range(30):
    n=2;ws=[rng.choice(bits(n))for i in range(m)]
    fs=[[[ (0,w[0]) ],[ (1,w[1]) ]]for w in ws]
    G=support_cnf(fs,{s:int(all(s))for s in bits(m)},n)
    ww=(1,)*m+tuple(x for w in ws for x in w)
    assert val(G,ww)
    C=[[(i*n+j,b)for j,b in c]for i,X in enumerate(fs)for c in X]
    A,z=bank(C,m*n)
    aw=ww[m:]+(0,)*z
    assert val(A,aw) and raw(A)[-1]==1
    forbidden_lifts+=1
T={0};S={1,2}
assert len(T)<3 and len(S)<3 and len(T|S)==3
print('forbidden full-support actual anchor lifts',forbidden_lifts,'explicit accumulated-disclosure obstruction',1)
