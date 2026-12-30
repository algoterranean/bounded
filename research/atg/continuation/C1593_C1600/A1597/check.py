from itertools import product,combinations
from random import Random
rng=Random(1597)
def bits(n):return list(product((0,1),repeat=n))
def val(f,w):return all(any(w[j]==p for j,p in c)for c in f)
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def basis_menu(S,k):
    n=len(S[0]);terms=[I for i in range(k+1) for I in combinations(range(n),i)]
    piv={};M=[]
    for a in S:
        row=sum(int(all(a[i]for i in I))<<j for j,I in enumerate(terms))
        while row and row.bit_length()-1 in piv:row^=piv[row.bit_length()-1]
        if row:piv[row.bit_length()-1]=row;M.append(a)
    return M
def decode(a,eta,seed):
    # Adaptive parity queries: successful branch of at most two observations;
    # opposite branch reads *all* coordinates, so no global read bound.
    n=len(a);rand=Random(seed*1009+eta)
    c0=[rand.randrange(2)for _ in a]
    q0=sum(c*x for c,x in zip(c0,a))%2
    if q0:
        return tuple((a[i%n]^(eta>>i&1))for i in range(6)),n
    c1=[rand.randrange(2)for _ in a]
    # Second coefficients depend on first observed bit and descriptor.
    c1[(eta+q0)%n]^=1
    q1=sum(c*x for c,x in zip(c1,a))%2
    rand2=Random(seed+eta*101+q1)
    return tuple(rand2.randrange(2)for _ in range(6)),2
controls=short_paths=high_paths=menu_hits=0
for n in range(3,9):
  for trial in range(90):
    F=[[(rng.randrange(n),rng.randrange(2))for _ in range(rng.randrange(1,4))]for _ in range(rng.randrange(10))]
    S=[a for a in bits(n)if val(F,a)]
    if not S:continue
    M=basis_menu(S,2);assert set(M)<=set(S) and raw(F)[-1]==1
    seed=rng.randrange(10000)
    eta=rng.randrange(16);a=rng.choice(S)
    w,reads=decode(a,eta,seed)
    K=[[(rng.randrange(6),rng.randrange(2))for _ in range(rng.randrange(1,4))]for _ in range(rng.randrange(8))]
    # Actual raw arbitrary CNF with at least the submitted late witness.
    K=[cl for cl in K if val([cl],w)]
    assert val(K,w) and raw(K)[-1]==1
    controls+=1
    if reads<=2:
        short_paths+=1
        assert any(decode(a0,eta,seed)[0]==w for a0 in M)
        assert any(val(K,decode(a0,e,seed)[0])for e in range(16)for a0 in M)
        menu_hits+=1
    else:high_paths+=1
# Clock inequality checks with integer bit lengths, avoiding giant exponentiation.
clock=0
for n in range(1,101):
    beta=n*n+3
    C,A=9,13
    d=20*(n+beta+2)**2
    assert C*beta+A*(n+d+2).bit_length()<=d-A
    for L in (0,1,2,17,2**40):
        assert C*beta+A*(n+d+L+2).bit_length()<=d*max(1,(L+2).bit_length()-1)
        clock+=1
print('raw old/late controls',controls,'short adaptive paths',short_paths,'other high-read paths',high_paths,'menu+eta hits',menu_hits,'clock checks',clock)
