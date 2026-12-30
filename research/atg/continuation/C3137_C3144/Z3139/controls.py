"""Actual ST compiler: positive CP witnesses and independent finite minrank tests."""
from st_tensor import *
import itertools as it,random
rng=random.Random(3139)
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    while r>=4:r^=7<<(r.bit_length()-3)
    return r
def rank(A,mul,field):
    A=[row[:]for row in A];r=0
    for j in range(len(A[0])):
        p=next((i for i in range(r,len(A))if A[i][j]),None)
        if p is None:continue
        A[p],A[r]=A[r],A[p]
        d=next(v for v in range(1,field)if mul(A[r][j],v)==1)
        A[r]=[mul(v,d)for v in A[r]]
        for i in range(r+1,len(A)):
            v=A[i][j]
            if v:A[i]=[a^mul(v,b)for a,b in zip(A[i],A[r])]
        r+=1
    return r
def matrix_at(R,s):
    n=R.dim[0];A=list(R.constants)
    for i,(rs,cs)in enumerate(R.matrices):
        for r in rs:
            for c in cs:A[r*n+c]^=s[i]
    return [A[i*n:(i+1)*n]for i in range(n)]
def structural(R):
    n=R.dim[0];core=[i for i in range(n)if i%3!=2]
    symbolic=[bool(x)for x in R.constants]
    for rs,cs in R.matrices:
        for r in rs:
            for c in cs:symbolic[r*n+c]=True
    for i in core:
        for j in core:assert symbolic[i*n+j]==(i==j)
    pairs=0
    for t in range(2,n,3):
        for i in core:
            if i//3!=t//3:
                assert not(symbolic[t*n+i]and symbolic[i*n+t]);pairs+=1
    return pairs
# Independently evaluate every small actual assigned affine matrix and
# enforce the exact minrank lower/upper equivalence with its normalized system.
# For assignments attaining threshold, normalized quadratic equations hold,
# and the old original variables extracted via R.central satisfy input.
minrank_cases=0
for E,expected in [([('const',0,1,None)],4),([('const',0,0,None),('const',0,1,None)],None)]:
    R=compile_system(E);nr=len(R.normalized);d=len(R.matrices)
    assert structural(R)>0
    mn=R.dim[0]
    for s in it.product((0,1),repeat=d):
        r=rank(matrix_at(R,s),lambda a,b:a&b,2);mn=min(mn,r);minrank_cases+=1
        assert r>=2*nr
        if r==2*nr:assert all(eval_eq(e,s,lambda a,b:a&b)for e in R.normalized)
    assert (mn==2*nr)==(expected is not None)
# Random actual GF2 and GF4 satisfying systems, including multiply copies
# with repeated variable IDs (normalizer removes repeats).
cases=rows=bits=checks=0
for field,mm in [(2,lambda a,b:a&b),(4,mul)]:
    for t in range(10):
        s={0:rng.randrange(field),1:rng.randrange(field)}
        s[2]=mm(s[0],s[0]);s[3]=s[2]^s[1];s[4]=mm(s[3],s[0]);s[5]=s[4]
        E=[('mul',2,0,0),('add',3,2,1),('mul',4,3,0),('eq',5,4,None)]
        R=compile_system(E);structural_count=structural(R)
        w=R.witness(s,mm)
        assert R.check_witness(w,mm)
        sr=extract_solution(R,w,mm,lambda a:next(b for b in range(1,field)if mm(a,b)==1))
        assert all(eval_eq(e,sr,mm)for e in E)
        # Full actual original factor tuple mutation on literal output coordinate.
        bad=list(w);bad[R.dim[0]+R.dim[1]]^=1
        assert not R.check_witness(bad,mm)
        concrete=R.assignment(s,mm);M=matrix_at(R,concrete)
        assert rank(M,mm,field)==2*len(R.normalized)
        cases+=1;rows+=R.k;bits+=len(R.T);checks+=structural_count
print('actual ST positive CP tuples',cases,'total rank terms',rows,'dense tensor coordinates',bits,'structural offblock zero pairs',checks,'exact GF2 matrix assignments',minrank_cases,'mutated reject',cases)

# Historical raw parser/validator, independent of our compiler.
from pathlib import Path
import importlib.util,sys
path=Path(__file__).resolve().parents[2]/'C1201/native_wrapper1130.py'
spec=importlib.util.spec_from_file_location('st_native',path);N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
F=[[(0,True),(1,False)],[(1,True)]]
raw=N.encode_formula(F);R,lift,n=closure_system(raw)
assert n==2 and N.raw_verify(raw,(1,1))
w=R.witness(lift((1,1),lambda a,b:a&b),lambda a,b:a&b)
assert R.check_witness(w,lambda a,b:a&b)
s=extract_solution(R,w,lambda a,b:a&b,lambda a:1)
assert N.raw_verify(raw,tuple(s[i]for i in range(n)))
for bad in [(),(0,),(0,0,0),(0,0,0,1,1,1)]:
    if not bad:continue
    try:closure_system(bad)
    except ValueError:continue
    raise AssertionError('malformed accepted')
UF=N.encode_formula([[(0,True)],[(0,False)]])
RU,lu,nu=closure_system(UF)
for a in (0,1):
    assert not N.raw_verify(UF,(a,))
    try:RU.witness(lu((a,),lambda p,q:p&q),lambda p,q:p&q)
    except ValueError:continue
    raise AssertionError('UNSAT assignment lift accepted')
print('actual raw closure SAT witness',R.dim,R.k,'dense bits',len(R.T),'factor bits',len(w),'F2 reverse raw Val true; UNSAT actual',RU.dim,RU.k,'both assignments rejected')
