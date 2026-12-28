from itertools import product
from random import Random
rng=Random(1697)
def bits(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(w[j]==b for j,b in C) for C in F)
def bank(G,n):
    G=[tuple(dict.fromkeys(c))for c in G if not any((j,1-p)in c for j,p in c)]
    m=len(G);z=list(range(n,n+m));A=[]
    for j,c in enumerate(G):
        A.append(list(c)+[(z[i],1)for i in range(m)if i!=j])
        for v,p in c:A.append([(z[j],0),(v,1-p)]+[(z[i],1)for i in range(m)if i!=j])
    for i in range(m):
        for j in range(i+1,m):A.append([(z[i],0),(z[j],0)])
    return A,m
def raw(F):
    r=[]
    for C in F:
        r.extend([0,0,0])
        for j,b in C:r.extend([0,1,0 if b else 1]+[1,0,0]*(j+1)+[1,0,1])
        r.extend([0,0,1])
    return r+[1]
# Explicit finite Bad window fixture: four actual raw formulas on two vars,
# arbitrary verdict/acceptance table over 2-bit selector and 1-bit cert.
Fs=[ [[(0,1)]], [[(0,0)],[(0,1)]], [[(0,1),(1,0)]], [[(1,0)],[(1,1)]] ]
rows=lifts=proof_conditions=banked=0
for _ in range(80):
    accepts={(f,z):bool(rng.randrange(2))for f in range(4)for z in (0,1)}
    def actual_bad(w):
        f=2*w[0]+w[1]
        return val(Fs[f],w[2:4]) and accepts[f,w[4]]
    # Actual explicit CNF truth table for tiny Bad selector instance.
    G=[[(i,1-b)for i,b in enumerate(w)]for w in bits(5)if not actual_bad(w)]
    H,s=bank(G,5); assert raw(H)[-1]==1;banked+=1
    is_unsat=not any(actual_bad(w)for w in bits(5))
    for w in bits(5):
        assert val(G,w)==actual_bad(w);rows+=1
    for f in range(4):
      for z in (0,1):
        for a in bits(2):
            w=(f//2,f%2)+a+(z,)
            if accepts[f,z] and val(Fs[f],a):
                assert val(G,w)
                assert val(H,w+(0,)*s);lifts+=1
        # toy absolute sound proof checker = exact finite brute force;
        # if it accepts Bad, the candidate accepted c cannot label SAT as negative.
        if is_unsat and accepts[f,z]:
            assert not any(val(Fs[f],a) for a in bits(2))
        proof_conditions+=1
scale=0
for m in range(2,90):
 for j in range(1,8):
  for k in range(1,6):
    # |e|,|p|≤m and |F|≤m^j implies fixed polynomial closure.
    cap=(2*m+m**j+2)**k
    assert cap<=m**((j+3)*k)
    scale+=1
print('explicit Bad rows',rows,'banked windows',banked,'actual witness lifts',lifts,'soundness checker cases',proof_conditions,'polynomial scale comparisons',scale)
