"""Exact original rank/PCR lane specialization into the prior diagonal principle."""
from extension3623 import *
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3153_C3160/ROOT3159'))
sys.path.insert(0,str(base/'C3169_C3176/ROOT3175'))
import powers as PW
import identifiable as ID

def check_family(T,n,k,positions,fixed,W4):
    d=len(positions);u=k-len(fixed)
    assert 0<u<d
    raw_n=k*3*n;small_n=u*3*d
    N,A=axioms(T,(n,)*3,(1,)*(k+1),True)
    M,B=axioms(PW.diag(d),(d,)*3,(1,)*(u+1),True)
    assert N==2*raw_n and M==2*small_n
    # Original rank and Boolean lanes identical to archived code.
    _,old_a=old.eqpoly(T,(n,)*3,k)
    assert A[:len(old_a)]==[{m:1 for m in p} for p in old_a]
    position={i:j for j,i in enumerate(positions)}
    mapping={}
    for l,mode,i in product(range(k),range(3),range(n)):
        j=l*3*n+mode*n+i
        x=((l*3*d+mode*d+position[i],) if i in position else 0) if l<u else fixed[l-u][mode*n+i]
        mapping[j]=x
        mapping[j+raw_n]=((x[0]+small_n,) if isinstance(x,tuple) else 1-x)
    valid={frozenset(q) for q in B}
    valid.add(frozenset())
    for p in A:
        assert frozenset(PW.specialize(p,mapping)) in valid
    # The actual W4 rank decomposition solves the coordinate equations,
    # and adding Boolean constraints is essential to unsatisfiability.
    assert len(W4)==k and PW.cp(T,n,W4,PW.mul4)
    assert any(a not in (0,1) for w in W4 for a in w)
    return len(A),len(T),len(B)
cases=[]
for r in range(1,4):
    d=2**r;n=2*d;k=n
    R=PW.tensor_power(PW.M,2,r)
    T=PW.block(PW.diag(d),R)
    E=PW.rank_word_power(PW.W4,2,r,PW.mul4)
    W4=PW.diagwords(n,range(d))+tuple(PW.embed(z,n,range(d,n)) for z in E)
    fixed=tuple(PW.embed(z,n,range(d,n)) for z in PW.original_binary(r))
    cases.append(check_family(T,n,k,tuple(range(d)),fixed,W4))
for n in (6,8,10,12):
    t=n//4
    T,W4,fixed,full=ID.family(n,t)
    cases.append(check_family(T,n,n+1,tuple(range(2*t,n)),fixed,W4))
print('exact original tensor-family instances',len(cases),'PCR all-coordinate/Boolean/dual-specialization rows',sum(x[0] for x in cases),'dense cells',sum(x[1] for x in cases),'target diagonal axioms',sum(x[2] for x in cases))
