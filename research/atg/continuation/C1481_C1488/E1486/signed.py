"""Signed source calibration from local boundary involutions.
Weights are constructed BEFORE native truth-table log is read, using only
local parity expression signatures and fixed projector normalization.
"""
from itertools import product
from fractions import Fraction
from math import ceil, comb, factorial, log, prod
from pathlib import Path
import ast, argparse, json
HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--source-log",type=Path,default=HERE/"NestedParity.log")
parser.add_argument("--output",type=Path,default=HERE/"signed_model.json")
args=parser.parse_args()

omega=list(product((0,1),repeat=4))
targets=(0,1,0)
primes=(2,3,5)
m=12
# Two-site placement distance 1: rank functional log rank.
# Matrices are represented by their six diagonal coordinates.
C=(1,)*6
P=[tuple(int(k//2==j) for k in range(6)) for j in range(3)]
def add(*vectors): return tuple(sum(v[k] for v in vectors) for k in range(6))
def mul(c,v): return tuple(c*x for x in v)
def sub(a,b): return add(a,mul(-1,b))
def sumv(xs):
    z=(0,)*6
    for x in xs:z=add(z,x)
    return z

# Derived only from desired block rank/divisibility, no row-specific
# cancellation weights, no final verifier/acceptance consulted.
D=[mul(p**m,P[j]) for j,p in enumerate(primes)]
coeff=[]
for j in range(3): coeff.append(sub(add(C,*coeff),D[j]))
anchor=mul(len(omega),C)

def signature(x,rs=targets):
    return tuple(x[j]^x[j+1]^rs[j] for j in range(3))
def char(x,j,rs=targets): return 1-2*signature(x,rs)[j]
def flip(x,j): return tuple(b^int(i>j) for i,b in enumerate(x))
def weight(x,rs=targets): return add(C,*(mul(char(x,j,rs),coeff[j]) for j in range(3)))
weights={x:weight(x) for x in omega}

# Boundary invariance is actual free witness coordinate transformation.
# It changes no source code, query pair or physical first-terminal record
# of the initial tautology calls, just their independent valid YES bits.
boundary_controls=0
for rs in product((0,1),repeat=3):
    for x in omega:
        for j in range(3):
            y=flip(x,j)
            assert flip(y,j)==x and y!=x
            u=signature(x,rs); v=signature(y,rs)
            assert v==tuple(a^int(k==j) for k,a in enumerate(u))
            boundary_controls+=1
    assert sumv(weight(x,rs) for x in omega)==anchor
    for j in range(3):
        assert sum(char(x,j,rs) for x in omega)==0

# Load independently checked native source output only after weight rule.
text=args.source_log.read_text()
lines=text.splitlines()
assert lines[0]=="(true, false, false)"
def read_matrix(start):
    i=text.index("[[",start)
    dep=0
    for j in range(i,len(text)):
        dep+=int(text[j]=="[")-int(text[j]=="]")
        if dep==0: return ast.literal_eval(text[i:j+1]),j+1
    raise ValueError("missing bracket")
rr,pos=read_matrix(0)
rc,pos=read_matrix(pos)
assert len(rr)==len(rc)==16
assert {tuple(r[:4]) for r in rr}==set(omega)
assert {tuple(r[:4]) for r in rc}==set(omega)
R={tuple(r[:4]):r for r in rr}
S={tuple(r[:4]):r for r in rc}
actual_first={}
cycle_first={}
for x in omega:
    r=R[x]; s=S[x]
    assert len(r)==12 and len(s)==13
    assert r[4:8]==s[4:8]==[1]*4 # actual Q first-stage
    assert r[-1]==s[-1]==1 # exact pair congruence
    assert tuple(1-q for q in r[8:11])==signature(x)
    assert r[8:11]==s[8:11]
    actual_first[x]=next((j for j,q in enumerate(r[8:11]) if q==0),None)
    cycle_first[x]=next((j for j,q in enumerate(s[8:12]) if q==0),None)
    assert s[11]==int((x[0]^x[3])==0)

blocks=[[x for x in omega if actual_first[x]==j] for j in range(3)]
T=[sumv(weights[x] for x in b) for b in blocks]
assert all(any(w) for w in weights.values())
assert sumv(weights.values())==anchor
for j,b in enumerate(blocks):
    # This identity needs no successful row: previous characters are+1,
    # current−1, future character cancels by suffix involution.
    for i in range(j+1,3):
        assert all(flip(x,i) in b for x in b)
        assert sum(char(x,i) for x in b)==0
    assert T[j]==mul(len(b),D[j])
    assert sum(v!=0 for v in T[j])==2

# Exact integer and rank controls for hypothetical all-failure sum A.
# Type blocks have disjoint support and rank 2^N * multinomial.
def val(x,p):
    if x==0:return float("inf")
    v=0
    while x%p==0:x//=p;v+=1
    return v
A=sumv(T)
for N in range(1,10):
    all_size=0
    types=[(a,b,N-a-b) for a in range(N+1) for b in range(N-a+1)]
    bounds={}
    for j,p in enumerate(primes):
        k=(N+5)//6
        retained=0
        for ns in types:
            multiplicity=factorial(N)//prod(factorial(v) for v in ns)
            rank=(2**N)*multiplicity
            if j==0:all_size+=rank
            coeff_type=prod(T[i][2*i]**ns[i] for i in range(3))
            if ns[j]>=k:
                assert coeff_type % (p**(m*k))==0
            else:retained+=rank
        closed=(2**N)*sum(comb(N,z)*2**(N-z) for z in range(k))
        assert retained==closed
        # Chernoff generating function exact bound, θ=2/5.
        theta=Fraction(2,5)
        assert retained<=2**N * (2+theta)**N * theta**(-(k-1))
        # On the actual anchor, not the hypothetical A, the
        # purported congruence can fail: p3/p5 pure discarded block.
        if p in (3,5):assert (16**N)%(p**(m*k))!=0
        bounds[p]=retained
    assert all_size==6**N
    print(f"N={N}: ranks {bounds} of {6**N}, b={m*((N+5)//6)}")
assert (Fraction(12,5)**6/Fraction(2,5))<3**6
assert 30**2>sum(abs(v) for v in anchor)
assert all(p**2<sum(abs(v) for v in anchor) for p in primes)

# Closing cycle with incompatible target: same source prefix and weights,
# new actual fourth first-failure block. Cannot omit it from types.
B4=[x for x in omega if cycle_first[x]==3]
assert all(cycle_first[x] is not None for x in omega)
T4=sumv(weights[x] for x in B4)
assert add(A,T4)==anchor
assert sum(v!=0 for v in T4)==6
assert all(min(val(v,p) for v in T4)<2 for p in primes)
assert set(B4)=={x for x in omega if actual_first[x] is None}
print(f"boundary controls={boundary_controls}; actual first failure sizes={[len(b) for b in blocks]}; passing source mass={sum(v is None for v in actual_first.values())}/16")
print("anchor diag",anchor,"norm",sum(abs(x) for x in anchor))
print("failure block diag",T)
print("incompatible closure fourth block",T4,"valuations",[min(val(v,p) for v in T4) for p in primes],"rank6: type-discard strictness fails")
out={"sites":[0,1],"projector_diagonals":P,"primes":primes,"m":m,"C":C,"character_coefficients":coeff,"anchor":anchor,
     "rows":[{"initial_witness_bits":x,"local_signature":signature(x),"weight":weights[x],"actual_Q_row":R[x],"actual_cycle_Q_row":S[x]} for x in omega],
     "actual_first_failure_blocks":T,"incompatible_cycle_fourth_block":T4}
args.output.write_text(json.dumps(out,indent=2)+"\n")
