from robust import *
from random import Random
rng=Random(3258)
for j in range(1,13):
    for h in (2,3,5,10,100):
        for _ in range(20):
            delta=rng.randrange(0,100);b=rng.randrange(1,100)+delta;s=max(1,(h*delta+1)*(j-1)*b)+rng.randrange(8)
            M,N,K,slack,gap=budget(s+b-delta,s+b,s,j,h)
            assert gap>=M-M//h and slack<=M//h
print('integer robust budgets',12*5*20,flush=True)
# Actual small ST normalized equation with one failed constant. No huge
# theorem-scale pure power allocated; this is the exact merged-core tensor.
R=ST.compile_system([('const',0,0,None)])
good={0:0};bad={0:1}
M=5
for bad_set in [set(),{0},{1,3},{0,1,3}]:
    T,d,v=outer_terms(R,good,bad,M,bad_set)
    gs,r,slack=extract(R,v,M)
    print('merged actual ST',M,'designated bad',sorted(bad_set),'extracted good',gs,'rank residual budget',r,'slack',slack,flush=True)
    assert len(v)==R.k*M+len(bad_set) and len(gs)>=M-len(bad_set)
# A genuine basis mix of THREE residual factors in separate copies, same
# merged constant third coordinate. Each block restriction may gain two
# nonzero terms even without extra global terms.
T,d,v=outer_terms(R,good,bad,M,set())
a,b,c=R.dim;ix=[z*R.k+len(R.matrices)for z in range(3)]
assert all(v[i][2][-1]and sum(v[i][2])==1 for i in ix)
before=[local_nonzero_count(v,a,c,z,M)for z in range(M)]
u,S,V=mix_const(v,ix)
assert len(u)==len(v) and P.check(T,d,u,mul2)
after=[local_nonzero_count(u,a,c,z,M)for z in range(M)]
assert max(after)>max(before)
gs,r,slack=extract(R,u,M)
assert len(gs)==M
print('mixed constant actual matrix',S,'local counts',before,after,'good blocks',gs,'global count',len(u),'residual',r,'slack',slack,flush=True)
# Native SAT update image, actual all-zero reference and true y=1 witness.
# Check complete merged coordinate identity by sparse nonzero dictionary;
# zero positions are covered by exact dictionary equality, without allocating
# the huge full dense powered source. This is the retained+merged image only.
raw=tuple(U.N.encode_formula([]));n0,D=U.dag(raw);R=ST.compile_system(D.eqs)
good=D.evaluate([1],0,mul2);bad=D.evaluate([0],0,mul2)
assert n0==0 and U.N.raw_verify(raw,())
oldT,oldCP,cell=U.almost_witness(R,bad);goodCP=P.unpack(R.witness(good,mul2),R.dim)
E=(P.unit(R.dim[0],cell),P.unit(R.dim[1],cell),P.unit(R.dim[2],R.dim[2]-1))
M=3;T,d=merged_sparse(R,M)
v=embed(goodCP,R,M,0)+embed(oldCP+[E],R,M,1)+embed(goodCP,R,M,2)
assert sparse_check(T,d,v)
gs,r,slack=extract(R,v,M)
assert len(gs)>=2
found,r=A.bit_extract(R,v,M)
assert all(vals[n0]==1 and U.N.raw_verify(raw,tuple(vals[i]for i in range(n0)))for _,vals in found)
print('actual native empty SAT merged',d,'nonzero',len(T),'factors',len(v),'good',gs,'residual',r,'slack',slack,flush=True)
