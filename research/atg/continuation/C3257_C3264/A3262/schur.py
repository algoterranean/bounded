"""Symbolic exact diagonal Schur residual on actual arbitrary ST coefficients,
not assuming normalized copy equalities or supplied witness particular form."""
from pathlib import Path
from collections import defaultdict
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
import update3247 as U
N=U.N;ST=U.ST
def add(dst,src):dst.symmetric_difference_update(src)
def pmul(A,B):
    C=set()
    for a in A:
        for b in B:add(C,{tuple(sorted(set(a)|set(b)))})
    return C
counts=[0]*5
for clauses in [[],[[]],[[(0,1)]],[[(0,1)],[(0,0)]]]:
    raw=N.encode_formula(clauses);_,D=U.dag(raw);R=ST.compile_system(D.eqs)
    n=R.dim[0];M=defaultdict(set)
    for k,b in enumerate(R.constants):
        if b:M[k//n,k%n].add(())
    for h,(I,J) in enumerate(R.matrices):
        for i in I:
            for j in J:M[i,j].add((h,))
    piv=[i for i in range(n)if i%3!=2]
    for i in piv:
        for j in piv:assert M[i,j]==({()}if i==j else set())
    for ell,(op,w,u,v) in enumerate(R.normalized):
        z=3*ell+2;poly=set(M[z,z])
        for i in piv:
            p=pmul(M[z,i],M[i,z]);add(poly,p)
            if i//3!=ell:assert not p;counts[3]+=1
        expected={(w,)}
        if op=='add':add(expected,{(u,)});add(expected,{(v,)})
        elif op=='mul':add(expected,{tuple(sorted(set((u,v))))})
        elif op=='eq':add(expected,{(u,)})
        elif op=='const' and u:add(expected,{()})
        assert poly==expected
        counts[1]+=1;counts[2]+=len(poly)
    counts[0]+=1;counts[4]+=len(piv)**2
print("actual ST cores, exact symbolic Schur diagonals, residual monomials, offblock-zero products, pivot cells",counts)
