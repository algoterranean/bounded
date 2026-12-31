from sumtrain import *
from random import Random
rng=Random(3287)
# Exact actual small ST tensor, all legs independently structured.
R=A.ST.compile_system([('const',0,0,None)]);d=R.dim
factors=P.unpack(R.witness({0:0},A.mul2),d);k=len(factors)
T=bytes(R.T)
assert P.check(T,d,factors,A.mul2)
for j in [1,2,9,31]:
    tr=[scalar_train(factors,a,j)for a in range(3)]
    assert full_mismatch(T,d,k,j,tr) is None
    if j==1:assert all(word_entry(T,d,k,j,tr,w)==0 for w in product(list(product(*map(range,d))),repeat=j))
    if j==2:
        alpha=list(product(*map(range,d)))
        assert all(word_entry(T,d,k,j,tr,tuple(rng.choice(alpha)for _ in range(j)))==0 for _ in range(128))
# Mix first two actual width-one tracks with two cancellable identical
# arbitrary matrix product contributions to one entire factor list.
j=7;tr=[scalar_train(factors,a,j)for a in range(3)]
for axis in range(3):
    layers=[]
    for r in range(j):
        table={}
        for key,row in tr[axis].layers[r].items():
            v=rng.randrange(2)
            table[key]=(row[0],v<<1,v<<2)
        layers.append(table)
    tr[axis]=Train((3,)*(j+1),7,7,layers)
assert full_mismatch(T,d,k,j,tr) is None
# Three-leg noncanonical arbitrary small matrix-product candidates, explicit
# reference parity over actual word t and output coordinate.
trials=16;dim=(2,2,2);k2=2;j=2;T2=bytes(rng.randrange(2)for _ in range(8));alphabet=list(product(*map(range,dim)))
for _ in range(trials):
    zs=[Train((2,)*(j+1),rng.randrange(4),rng.randrange(4),[{(t,x):tuple(rng.randrange(4)for _ in range(2))for t in range(k2)for x in range(2)}for r in range(j)])for a in range(3)]
    w=full_mismatch(T2,dim,k2,j,zs)
    exp=next((word for word in product(alphabet,repeat=j)if word_entry(T2,dim,k2,j,zs,word)),None)
    assert (w is None)==(exp is None)
    if w is not None:assert word_entry(T2,dim,k2,j,zs,w)==1
# Actual guarded native SAT base, literal full input and structured witness
# wires j1. Large j proof external; do not allocate huge padded dense base.
from canon import Plan
raw=A.N.encode_formula([]);base=Plan(raw,1,1);n,ks=base.n,base.k
inp=compact_sat_map(W.mark(raw),False);ww=compact_sat_up(W.mark(raw),W.mark(()),False)
assert compact_verify(inp,ww)
assert not compact_verify(inp,ww[:-1]) and not compact_verify(inp,())
assert not compact_verify_growing(inp,ww)
large=Plan(raw,base.q,1)
assert large.j==base.q and large.N==large.n**large.j and large.K==large.k**large.j
print('symbolic growing descriptor j, base side, powered side bits',large.j,large.n,large.N.bit_length(),flush=True)
print('actual ST',d,k,'all-leg valid powers',4,'width3 cancellation all legs',1,'small arbitrary matrix product comparisons',trials,flush=True)
print('actual guarded native compact wire',n,ks,'input/witness bits',len(inp),len(ww),'malformed/unpaid growing rejects',3,flush=True)
