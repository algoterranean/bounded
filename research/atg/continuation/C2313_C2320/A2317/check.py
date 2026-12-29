"""A2317: actual historical Val/Q rejection syndrome, not abstract SAT oracle."""
import sys,random
from itertools import product
from pathlib import Path
from math import comb
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def mark(w):return bytes(Q.mark(w))
def dot(a,b):return (a&b).bit_count()%2
def rank(vs):
    piv={}
    for x in vs:
        while x:
            i=x.bit_length()-1
            if i not in piv:piv[i]=x;break
            x^=piv[i]
    return len(piv)
def spaces(d):
    S={frozenset((0,))}
    for a in range(1,1<<d):
        S.update(T|frozenset(x^a for x in T) for T in list(S))
    return list(S)
rng=random.Random(2317)
tests=weighted=0
for d in (1,2,3,4,5):
    S=spaces(d)
    for _ in range(60):
        B=set(rng.sample(range(1,1<<d),rng.randrange(1,1<<d)))
        K=min(d-(len(T).bit_length()-1) for T in S if not T&B)
        assert K<=len(B).bit_length() # 2^K>B ensures exact hash
        lam=any(all(dot(a,b) for b in B) for a in range(1<<d))
        # augmented equation system H a = 1 solvability
        assert lam==(rank(B)==rank([b|(1<<d) for b in B]))==(K==1)
        tests+=1
        bad=[rng.choice(tuple(B)) for _ in range(rng.randrange(1,72))]
        for k in range(1,d+1):
            # random H with repetitions: count equivalent using all kernels
            # min over codimension ≤ k; expectation guarantees bound
            q=min(sum(x in T for x in bad) for T in S
                  if d-(len(T).bit_length()-1)<=k)
            assert q*(1<<k)<=len(bad)
            weighted+=1
print('critical-number / augmented affine rank tests',tests,'weighted collision tests',weighted)
# Full unit cube completely realizes all nonzero error signatures, forcing k=d.
for d in range(1,6):
    F=mark(N.encode_formula(tuple(((j,1),) for j in range(d))))
    for bits in product((0,1),repeat=d):
        e=sum((1-x)<<j for j,x in enumerate(bits))
        assert Q.val(F,mark(bits))==(e==0)
    assert min(d-(len(T).bit_length()-1) for T in spaces(d) if not (T-{0}))==d
# Exact linear fingerprint with large scalar count diversity and large clause core.
# Rows F_i omit distinct coordinate block B_i, require all other positive units.
# Same width retained by tautological width marker; all actual distinct clauses.
n=6
B=[];m=0
for i in range(n):B.append(set(range(m,m+i+1)));m+=i+1
W=[tuple(int(j not in block) for j in range(m)) for block in B]
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=mark((1,))
matrix=[];qbits=checks=0
for i in range(n):
    clauses=[((j,1),) for j in range(m) if j not in B[i]]
    clauses.append(((m-1,0),(m-1,1)))
    F=mark(N.encode_formula(clauses))
    # Actual genuine packet for own witness
    M=N.Machine(Q.unmark(F),5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=Q.packet(P.build(E,Q.unmark(F),hist,1,W[i]))
    assert Q.qcheck(E,clock,F,b'',z,ep)
    qbits+=len(z)
    # All prior distinct supports disjoint; min core i, count diversity i.
    badsupports=[];row=[];H={min(B[j]) for j in range(i)}
    for j,w in enumerate(W):
        e={v for v in range(m) if v not in B[i] and not w[v]}
        real=bool(Q.val(F,mark(w)));assert real==(i==j)==(not e)
        if j<i:
            badsupports.append(e)
            assert len(H&e)==1
        hashbit=len(H&e)%2
        row.append(1-hashbit)
        # Actual one-sided modular phase; future invalid columns unclassified.
        if j<i:assert row[-1]==0
        if j==i:assert row[-1]==1
        checks+=1
    assert len(set(map(len,badsupports)))==i
    assert all(not (a&b) for j,a in enumerate(badsupports) for b in badsupports[j+1:])
    assert len(H)==i
    matrix.append(sum(v<<j for j,v in enumerate(row)))
assert rank(matrix)==n
print('historical full Q',n,'packet bits',qbits,'same-width crossed Val',checks,
      'largest rejecting core and scalar variety',n-1,'syndrome degree',1)
# Cross-check polynomial support degree≤3k on actual normalized-style clauses.
# Möbius expansion over Boolean cube: coefficient at subset S = XOR over T⊆S f(T).
expansions=0
for m in (3,4,5,6):
    for _ in range(20):
        C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(m),rng.randrange(1,4)))
           for t in range(8)]
        C.append(((m-1,0),(m-1,1)))
        F=mark(N.encode_formula(C))
        for k in (1,2):
            H=[rng.randrange(1<<len(C)) for _ in range(k)]
            vals=[]
            for w in range(1<<m):
                bits=tuple((w>>j)&1 for j in range(m))
                e=sum(int(not any(bits[j]==b for j,b in cl))<<i for i,cl in enumerate(C))
                actual=Q.val(F,mark(bits));assert actual==(e==0)
                y=int(not any(dot(a,e) for a in H))
                vals.append(y)
            coef=vals.copy()
            for i in range(m):
                for j in range(1<<m):
                    if j>>i&1:coef[j]^=coef[j^(1<<i)]
            assert all(c==0 or j.bit_count()<=3*k for j,c in enumerate(coef))
            expansions+=1
print('actual normalized clause syndrome Boolean polynomial expansions',expansions)
