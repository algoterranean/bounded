"""Finite standard checks for PI977; not a verification of cut construction."""
import math
from sympy import Poly, symbols, factorint
X = symbols('X')
cases = [(2,5,2,5),(3,7,3,3),(4,17,3,3),(5,11,2,2),(6,13,2,2),(10,41,6,2)]
period_checks=0
frob_checks=0
splitting_checks=0
for d,q,a,maxn in cases:
    assert len({pow(a,i,q) for i in range(q-1)}) == q-1
    for n in range(1,maxn+1):
        M=d**n
        poly=Poly(X**M-a,X,modulus=q)
        assert poly.is_irreducible, (d,q,n)
        splitting_checks+=1
        # Multiplication-by-Frobenius on x has actual period exactly M.
        exp=1
        coef=1
        for k in range(1,M+1):
            coef=pow(coef,q,q)*pow(a,(exp*q)//M,q)%q
            exp=(exp*q)%M
            assert ((exp,coef)==(1,1)) == (k==M)
            frob_checks+=1
        # valuation formula for each prime of d and nontrivial degrees
        for ell in factorint(d):
            def val(v):
                c=0
                while v%ell==0: c+=1;v//=ell
                return c
            for D in range(1,33):
                assert val(q**D-1)==val(q-1)+val(D)
                period_checks+=1
print("PASS",splitting_checks,"exact irreducibility tests",frob_checks,"Frobenius period steps",period_checks,"valuations")
# Exact integer AM-GM check for balanced tower degree-list costs.
frontier_checks=0
for d in range(2,9):
    for n in range(1,31):
        for h in range(1,n+1):
            k,r=divmod(n,h)
            B=[k+1]*r+[k]*(h-r)
            degrees=[d**j for j in B]
            S=sum(degrees)
            assert math.prod(degrees)==d**n
            assert S**h>=h**h*d**n
            assert S**h<=d**h*h**h*d**n
            frontier_checks+=1
print("PASS",frontier_checks,"balanced tower cost bounds")
