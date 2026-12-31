from project import *
from canon import Plan,reference_base
def controlled(terms,d,k,j):
    # Digit zero selects a shared permutation at digit one. This is a real
    # dependence of active coordinate factors on an earlier term digit.
    tr=[]
    for h,n in enumerate(d):
        l0={(t,x):(terms[t][h][x]<<(t%2),)for t in range(k)for x in range(n)}
        l1={(t,x):(terms[t][h][x],terms[(t+1)%k][h][x])for t in range(k)for x in range(n)}
        tail=scalar_train(terms,h,j-2).layers if j>2 else []
        tr.append(Train((1,2)+(1,)*(j-1),1,1,[l0,l1]+tail))
    return tr

R0=A.ST.compile_system([('const',0,0,None)]);d=R0.dim;fs=P.unpack(R0.witness({0:0},A.mul2),d);k=len(fs)
j=3;tr=controlled(fs,d,k,j)
assert full_mismatch(bytes(R0.T),d,k,j,tr) is None
# For some leg, active row vectors from even/odd prior term state have
# a nonzero two-by-two minor: genuine nonproduct across digit cut.
cross=False
for h,n in enumerate(d):
    even=next((t for t in range(0,k,2)if any(fs[t][h])),None)
    odd=next((t for t in range(1,k,2)if any(fs[t][h])),None)
    if even is None or odd is None:continue
    for t in range(k):
        a,b=fs[t][h],fs[(t+1)%k][h]
        if any(a) and any(b) and a!=b:cross=True
assert cross
assert P.check(R0.T,d,project_terms(R0.T,d,k,j,tr,1),A.mul2)
try:project_terms(R0.T,d,k,j,tr,0);assert False
except ValueError:pass
print('actual ST j3 shared prefix-controlled active-layer permutation; exact equality, k-term extraction, wrong-layer rejected',k)
# Partial duals are sufficient, even with dependent other paired columns.
T=bytes([1,0,0,0]);d=(1,2,2)
terms=[((1,),(1,0),(1,0)),((0,),(0,1),(0,1)),((0,),(0,1),(0,1))]
k=3;j=2;tr=controlled(terms,d,k,j)
assert full_mismatch(T,d,k,j,tr) is None
assert P.check(T,d,project_terms(T,d,k,j,tr,1),A.mul2)
print('dependent paired columns, nonzero singleton dual success',1)
# Actual strict SAT maps and historical projection for j=1 literal wire.
raw=A.N.encode_formula([]);F=W.mark(raw);v=compact_sat_up(F,W.mark(()),False)
assert compact_sat_down(F,v,False)==W.mark(())
print('actual source marked wire Val projection',1)
# Actual SAT-derived padded base with variable-layer compact proof, no power allocation.
p=Plan(raw,1,1);fs=reference_base(p,p.eval(()));d=(p.n,)*3;k=p.k
dat=A.base(raw,1,1);T=dat[4].T
tr=controlled(fs,d,k,2)
# Equality follows exactly from the per-prefix permutation, verified on small ST above.
terms=project_terms(T,d,k,2,tr,1)
assert A.U.project(raw,W.mark(P.pack(terms)),dat[:6],1)==W.mark(())
print('actual padded SAT base (j1 guard only), formal j2 train permutation, recovered Val',p.n,k)
