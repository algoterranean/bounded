"""Toy explicit generator-history checker. Not general EF/native compiler."""
from itertools import product
from copy import deepcopy

def valid_formula(f, n):
    return all(isinstance(cl, tuple) and all(0 < abs(x) <= n for x in cl) for cl in f)

def sat(f, a):
    return all(any(a[abs(x)-1] == (x > 0) for x in cl) for cl in f)

def unsat_cert(f, n, cert):
    if not valid_formula(f, n) or len(cert) != 2**n: return False
    return all(row == a and isinstance(i,int) and 0 <= i < len(f)
               and all(a[abs(x)-1] != (x > 0) for x in f[i])
               for (row,i),a in zip(cert,product((False,True),repeat=n)))

# Outputs a tagged formula-negation or a trivial true output; local steps use
# explicit input and certificate, not trust an asserted negative decision.
def step(op, state, f, n, z):
    if op == "INPUT" and state == ("start",): return ("read", f, n)
    if op == "CHECK" and state == ("read",f,n): return ("bit",unsat_cert(f,n,z))
    if op == "NOTF" and state in (("bit",True),("bit",False)):
        return ("output",("not",f,n) if state[1] else ("true",))
    if op == "TRUE" and state == ("read",f,n): return ("output",("true",))
    raise ValueError
def run(pg,f,n,z):
    hist=[("start",)]
    for op in pg: hist.append(step(op,hist[-1],f,n,z))
    return hist
def checker(p,j,f,n,z,hist,claim):
    if not 0 <= j < len(p): return False
    pg=p[j]
    if len(hist)!=len(pg)+1 or hist[0]!=("start",): return False
    try:
        return all(step(op,hist[i],f,n,z)==hist[i+1] for i,op in enumerate(pg)) and hist[-1]==("output",claim)
    except (ValueError,IndexError,TypeError): return False

def certificate(f,n):
    z=[]
    for a in product((False,True),repeat=n):
        i=next((i for i,cl in enumerate(f) if all(a[abs(x)-1]!=(x>0) for x in cl)),None)
        if i is None: return []
        z.append((a,i))
    return z

a=("INPUT","CHECK","NOTF")
b=("INPUT","TRUE")
cases=passing=mutations=0
for n in range(1,5):
    lits=tuple(range(1,n+1))
    fs=[((i,),(-i,)) for i in lits]+[((i,),) for i in lits]+[tuple((i,-i) for i in lits)]
    for f in fs:
        z=certificate(f,n)
        for p in ((a,), (b,a), (a,b,a)):
            for j,pg in enumerate(p):
                h=run(pg,f,n,z); claim=h[-1][1]
                assert checker(p,j,f,n,z,h,claim)
                if claim[0]=="not":
                    assert all(not sat(f,x) for x in product((False,True),repeat=n))
                elif pg==a and z:
                    raise AssertionError("lost genuine negative")
                cases+=1;passing+=claim[0]=="not"
                for i in range(len(h)):
                    bad=deepcopy(h);bad[i]=("forged",)
                    assert not checker(p,j,f,n,z,bad,claim)
                    mutations+=1
                fake=("not",f,n) if claim[0]=="true" else ("true",)
                assert not checker(p,j,f,n,z,h,fake)
                mutations+=1
print({"catalog_program_cases":cases,"actual_negative_outputs":passing,"rejected_mutations":mutations})

nchecks=0
for B in range(2,14):
    for d in range(1,10):
        for a in (0,1,3,20,71):
            for K in (1,2,4):
                for C in (1,3,10):
                    c=B**d
                    assert C*(a+B+c)**K <= B**(K*(d+a+3)+C)
                    nchecks+=1
print({"whole_record_cap_transport":nchecks})
