from itertools import product
from fractions import Fraction
import random
rng=random.Random(2009)
# Exact finite random row experiments; not simulation of asymptotic proof.
checks=0
for N,k in [(2,1),(3,2),(4,2),(4,3)]:
    p=Fraction(1,2**k)
    tables=0;exists=0;success=0
    for bits in product((0,1),repeat=N*k):
        rows=[all(bits[i*k:(i+1)*k]) for i in range(N)]
        tables+=1;exists+=any(rows)
        # Adaptive: inspect row0, if it fails inspect one next row chosen from revealed bits;
        # if no query success, output final previously unseen candidate.
        touched=[0]
        j=1+(bits[0]%(N-1))
        if not rows[0]:
            touched.append(j)
        if not any(rows[i] for i in touched):
            rem=[i for i in range(N) if i not in touched]
            if rem:touched.append(rem[0])
        success+=any(rows[i] for i in touched)
        assert len(touched)<=3
    assert Fraction(exists,tables)==1-(1-p)**N
    assert Fraction(success,tables)<=3*p
    print(f'{N} rows, {k} bits: {tables} exact tables, existence {Fraction(exists,tables)}, adaptive success {Fraction(success,tables)}')
    checks+=tables
# Toy padded circuit/seed verification: explicit exhaustive seed set, not PRG construction.
samplers=0
for _ in range(50):
    k=rng.randint(2,6);m=k+3
    accept={rng.randrange(2**k) for i in range(rng.randint(1,5))}
    hits=[s for s in range(2**m) if (s%(2**k)) in accept]
    assert hits and all((s%(2**k)) in accept for s in hits)
    assert Fraction(len(hits),2**m)==Fraction(len(accept),2**k)
    samplers+=1
# Sparse shortcut: disjoint longer witness addresses, earlier finite queried bits preserved.
S={};rounds=0
for i in range(1,8):
    n=i+3;query_length=n*n;L=n**3
    before=dict(S)
    transcript={str(j).zfill(query_length):rng.randrange(2) for j in range(n)}
    for a,b in transcript.items():
        if a not in S:S[a]=b
    witness=rng.randbytes(n)
    for j,b in enumerate(witness):
        addr=(f'1{i:04}{n:04}{j:04}').ljust(L,'0')
        assert addr not in S;S[addr]=int(b%2)
    assert all(S[k]==v for k,v in before.items())
    assert sum(v for a,v in S.items() if len(a)==L)<=L*L
    rounds+=1
print(f'{checks} total tables, {samplers} padded sampler checks, {rounds} sparse fresh-block rounds')
print('Finite controls; probability-one, PRG, PH and sparse forcing arguments paper-level.')
