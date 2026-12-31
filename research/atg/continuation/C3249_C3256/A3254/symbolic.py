"""Symbolic boolean-wire CP expansion of actual ROOT3247 ST core.
All coordinates compared as degree<=3 Boolean polynomials, no SAT oracle."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
import update3247 as U
ST=U.ST;N=U.N
Z=None;ONE=()
def mono(v):return (v,)
def mul(a,b):
    if a is None or b is None:return None
    return tuple(sorted(set(a)|set(b)))
def xorpoly(d,m):
    if m is not None:d.symmetric_difference_update({m})
def nonzero(vec):return [(i,x)for i,x in enumerate(vec)if x is not None]
def sparse_term(a,b,c):return (nonzero(a),nonzero(b),nonzero(c))
def build_symbolic(R):
    a,b,c=R.dim
    s={v:mono(i)for i,v in R.central.items()};s.update({v:mono(i)for v,i in R.copies.items()})
    for i,src in R.auxiliaries:s[i]=s[src]
    def bit(x):return s[x[1]] if isinstance(x,tuple)else ONE if x else Z
    terms=[]
    for i,(rs,cs)in enumerate(R.matrices):
        terms.append(([(j,ONE)for j in rs],[(j,ONE)for j in cs],[(i,ONE),(c-1,s[i])]))
    for j,M0 in enumerate(R.blocks):
        M=[[bit(x)for x in row]for row in M0]
        for l in range(2):
            x=[Z]*a;y=[Z]*b;z=[Z]*c
            for i in range(3):x[3*j+i]=M[i][l]
            y[3*j+l]=ONE;y[3*j+2]=M[l][2];z[-1]=ONE
            terms.append(sparse_term(x,y,z))
    assert len(terms)==R.k
    residual={}
    for j,(op,w,u,v) in enumerate(R.normalized):
        polys=[s[w]]
        if op=='add':polys += [s[u],s[v]]
        elif op=='mul':polys += [mul(s[u],s[v])]
        elif op=='eq':polys += [s[u]]
        elif op=='const':polys += [ONE if u else Z]
        coeff=set()
        for p in polys:xorpoly(coeff,p)
        if coeff:residual[((3*j+2)*b+3*j+2)*c+c-1]=coeff
    return terms,residual
counts=[0]*6
for clauses in [[],[[]],[[(0,1)]],[[(0,1)],[(0,0)]]]:
    raw=N.encode_formula(clauses);n,Dag=U.dag(raw);R=ST.compile_system(Dag.eqs)
    terms,res=build_symbolic(R);acc=defaultdict(set);a,b,c=R.dim
    for i,T in enumerate(R.T):
        if T:acc[i].add(ONE)
    for A,B,C in terms:
        for (i,u),(j,v),(k,w) in product(A,B,C):
            xorpoly(acc[(i*b+j)*c+k],mul(mul(u,v),w));counts[2]+=1
    assert {k:v for k,v in acc.items()if v}==res
    counts[0]+=1;counts[1]+=len(terms);counts[3]+=len(R.T);counts[4]+=len(res)
    # Actual DAG evaluate with y=1,t=0; only final residual can be nonzero.
    for x in product((0,1),repeat=n):
        sig=Dag.evaluate(list(x)+[1],0,U.mul2)
        def val(m):
            return all(sig[i] for i in m)
        nonzero_res=[idx for idx,poly in res.items() if sum(val(m)for m in poly)%2]
        expected=not N.raw_verify(raw,x)
        assert len(nonzero_res)==int(expected)
        if expected:
            last=[i for i,e in enumerate(R.normalized)
                  if e[0]=='const' and e[2]==0][-1]
            # Exact last const residual on T's constant slice.
            assert nonzero_res==[((3*last+2)*b+3*last+2)*c+c-1]
        counts[5]+=1
print("actual ST cores, symbolic CP terms, term-coordinate contributions, literal dense cells, symbolic residuals, DAG valuations",counts)
