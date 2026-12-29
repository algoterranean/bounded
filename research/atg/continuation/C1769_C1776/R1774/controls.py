from itertools import product
from random import Random

# Exact constants of PNP/Intuitionistic/CNFEncoding.lean and VerifierToken.lean.
def lit(j, positive):
    return ('01' if positive else '10')+'1'*j+'0'
def clause(ls):
    return ''.join(lit(j,p) for j,p in ls)+'00'
intro=clause([(0,True),(0,False)])+clause([(1,True),(1,False)])
contradiction=clause([(0,True)])+clause([(0,False)])
prefix=intro+contradiction
bitcodes=[clause([(0,True)]),clause([(1,True)])]
def enc(w): return prefix+''.join(bitcodes[int(b)] for b in w)+'11'
def dec(F):
    assert F.startswith(prefix) and F.endswith('11')
    S=F[len(prefix):-2]; bs=[]
    while S:
        i=next(i for i,c in enumerate(bitcodes) if S.startswith(c))
        bs.append(str(i)); S=S[len(bitcodes[i]):]
    return ''.join(bs)
N=0
for n in range(12):
    for tup in product('01',repeat=n):
        w=''.join(tup); assert dec(enc(w))==w
        assert len(enc(w))<=len(prefix)+2+6*n
        N+=1
# Descent: additional signing at >= current threshold never matches a later
# strictly smaller full-tag width; maintain all extra queries across chain.
rng=Random(1774); M=0
for i in range(5000):
    cur=rng.randrange(1,500); extras=[]
    while cur>1:
        if rng.randrange(2): extras.append(cur+rng.randrange(500))
        nxt=rng.randrange(1,cur)
        assert all(a>nxt for a in extras)
        M+=1; cur=nxt
print('passed',N,'actual raw code roundtrip/width controls;',M,'strict descent noncontamination checks')
