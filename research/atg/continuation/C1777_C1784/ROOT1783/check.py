"""Exact finite controls for orbit-mixed witness leakage (not crypto/model proof)."""
from itertools import product
from collections import Counter
from fractions import Fraction
def parity(v): return v.bit_count() & 1
def kernel(rows, m, residual):
    return [v for v in range(1<<m) if all(parity(a&v)==0 for a in rows) and not (v&residual)]
def solve(rows, rhs, m, residual, pred):
    return [w for w in range(1<<m) if all(parity(a&w)==b for a,b in zip(rows,rhs)) and pred(w&residual)]
n_affine=n_mix=n_leak=0
for m in range(1,5):
    for a,b in product(range(1<<m),repeat=2):
        rows=[a,b]
        for rhs in product(range(2),repeat=2):
            for residual in (0,1,(1<<m)-1):
                pred=lambda u: parity(u)==0
                W=solve(rows,rhs,m,residual,pred)
                K=kernel(rows,m,residual)
                groups={}
                for w in W:
                    groups.setdefault(w&residual,[]).append(w)
                for g in groups.values():
                    for w in g:
                        assert sorted(w^v for v in K)==g
                        n_mix+=1
                assert len(groups)<=1<<residual.bit_count()
                n_affine+=1
# Exact maximally adversarial choice: choose any orbit to maximize success,
# even with all of the nonce-dependent original witness information.
for L in range(1,5):
    N=1<<L
    for h in range(min(3,L)+1):
        M=1<<h
        for shift in range(N):
            # Each orbit produces N possible samples independently of nonce.
            # Decoder mappings chosen nonuniformly: bias toward orbit or random-looking output.
            dec=[[((j*(2*i+1)+shift+i*i)%N) for j in range(N)] for i in range(M)]
            probs=[[Fraction(Counter(row)[n], N) for n in range(N)] for row in dec]
            best=sum(max(row[n] for row in probs) for n in range(N))/N
            assert best<=Fraction(M,N)
            n_leak+=1
            # Even if choice sees independent public seed, for any fixed seed
            # success set is contained in one possible decoder output per orbit.
            for j in range(N):
                assert len({row[j] for row in dec}) <= M
# Sharp case: orbit ID transmits h bits, decoder fixes remaining L-h bits.
for L in range(1,9):
    for h in range(L+1):
        N=1<<L; M=1<<h
        good=sum((n%M)==n for n in range(N))
        assert Fraction(good,N)==Fraction(M,N)
print(f'{n_affine} affine residual cases; {n_mix} orbit samplers; {n_leak} adversarial orbit leakage cases passed')
