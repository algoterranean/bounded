from itertools import product
# Finite logical controls: truth sets encode proof implications in a finite toy model.
def subset(a,b):return a&~b==0
tag_cases=0
for m in range(1,6):
    M=(1<<m)-1
    for a in range(M+1):
        for c in range(M+1):
            if a&c:continue
            for d in range(M+1):
                assert subset(a|c,a|d)==subset(c,d)
                tag_cases+=1
# Descending finite cofinal chain of nonempty lattice elements. Partial order = inclusion.
lattice_cases=0
for m in range(1,5):
    M=(1<<m)-1
    # downward closed relative toy set depends on omitted witness semantics; use all subsets of M.
    elems=list(range(1,M+1))
    atoms=[a for a in elems if not any(b!=a and subset(b,a) for b in elems)]
    for seq in product(elems,repeat=3):
        if not all(subset(seq[i+1],seq[i]) for i in range(2)):continue
        if not all(any(subset(b,g) for b in seq) for g in elems):continue
        assert len(atoms)==1 and atoms[0]==seq[-1]
        assert all(subset(seq[-1],g) for g in elems)
        lattice_cases+=1
def cap_pow(n,c,N):
    # Exact floor(log_n N), then at most log_2 N multiplications.
    if c<1 or n<2 or n>N:return None
    q=N;k=0
    while q>=n:q//=n;k+=1
    if c>k:return None
    b=1
    for _ in range(c):b*=n
    assert b<=N
    return b
cap_cases=cofinal_cases=huge_cases=0
for n in range(1,35):
    for c in range(0,12):
        for N in range(1,140):
            out=cap_pow(n,c,N)
            ref=n**c if n>=2 and c>=1 and n**c<=N else None
            assert out==ref;cap_cases+=1
            if out is not None:
                for k in range(1,6):
                    if N<=n**k:
                        assert c<=k
                        cofinal_cases+=1
for n,c,N in ((2,2**10000,1000),(2**4000,1,100),(2,2**3000,2**1000)):
    assert cap_pow(n,c,N) is None;huge_cases+=1
# Toy certificate verification checks actual implication by finite truth-table equality,
# NOT by an implemented EF checker. Explicit payload size/cap still enforced.
def toy_cert(n,c,N,block,a,C,G,T):
    b=cap_pow(n,c,N)
    if b is None or len(block)!=b or any(x!=1 for x in block):return False
    return all((not g) or a[t] or C[t] for g,t in zip(G,T))
cert_cases=cert_accepted=0
for n,c,N in ((2,1,5),(2,2,5),(3,2,10),(2,10,5)):
    b=cap_pow(n,c,N)
    for a,C,G,T in product(product((0,1),repeat=2),repeat=4):
        if any(x or y for x,y in zip(a,C)):continue # omitted target in model fixture
        block=[1]*b if b is not None else []
        ok=toy_cert(n,c,N,block,a,C,G,T)
        if ok:
            assert not any(G)
            assert not toy_cert(n,c,N,block+[1],a,C,G,T)
            cert_accepted+=1
        cert_cases+=1
print('tag index implications',tag_cases,'finite descending cofinal chains',lattice_cases)
print('capped exponent comparisons',cap_cases,'cofinal-index bounds',cofinal_cases,'huge binary cutoff controls',huge_cases)
print('abstract guarded certificate cases',cert_cases,'accepted exact omitted examples',cert_accepted)
