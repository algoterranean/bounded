from witness import *
sys.path.insert(0,str(R/'C3337_C3344/D3340'))
from query_kernel import QueryKernel,START as QUERY_START

def constant(sign):
    q=1;rs=[N.Row(q if sign else q+1,tuple(w)+(1,)*6)for a,w in product(range(4),product(range(3),repeat=5))]
    return N.serialize(rs,q,5)

def residue(mod,yes_res):
    # Actual five-work source decision code, scanning input length modulo mod,
    # valid only for selected test query families, not universal SAT decider.
    rs=[]
    for s,a,w in product(range(mod),range(4),product(range(3),repeat=5)):
        if a==3:r=N.Row(mod if s==yes_res else mod+1,tuple(w)+(1,)*6)
        else:r=N.Row((s+int(a in(1,2)))%mod,tuple(w)+(2,)+(1,)*5)
        rs.append(r)
    return N.serialize(rs,mod,5)

cache={}
def run(E,F,expected,valid=True,limit=10_000_000):
    if E not in cache:
        K=QueryKernel(E);K.START=QUERY_START;cache[E]=(K,Wrapper(K))
    K,W=cache[E]
    M=N.Machine(F,2,W.q,W.row)
    queries=[];prev=None;outputs=[]
    n=len(expected)
    while M.s<W.q and M.t<limit:
        st=W.states[M.s]
        if st==('call_start',):
            assert M.head[0]==0 and not any(M.tapes[0].values())
            i=M.head[1];assert M.tapes[1].get(i)==2
            query=[];j=i+1
            while M.tapes[1].get(j,0)!=2:query.append(M.tapes[1].get(j,0));j+=1
            k=len(queries)
            child=tuple(F)
            for r,b in enumerate(expected[:k]):child+=N.encode_formula([[(r,b==1)]])
            child+=N.encode_formula([[(k,False)]])
            assert tuple(query)==child,(k,query,child)
            queries.append(tuple(query))
        M.step()
    assert M.s==W.q and tuple(M.out)==tuple(expected) and len(queries)==n,(M.s,W.q,M.out,M.t)
    assert N.raw_verify(F,tuple(M.out))==valid
    # Inspect actual final tape query (all literal units incl flipped signs).
    j=n+2;final=[]
    while M.tapes[1].get(j,0)!=2:final.append(M.tapes[1].get(j,0));j+=1
    assert tuple(final)==tuple(F)+tuple(b for i,v in enumerate(expected)for b in N.encode_formula([[(i,v==1)]]))
    print('actual native W_e code/source states/target states/bits/hash',K.q0,W.q,*W.digest(),'raw/witness/queries/elapsed',len(F),M.out,len(queries),M.t,'Val',valid,flush=True)
    return W,M,queries

F0=N.encode_formula([[(0,False)],[(2,False)]])
W0,M0,Q0=run(constant(True),F0,[0,0,0]) # original name hole retained
F1=N.encode_formula([[(0,True)],[(1,True)]])
run(constant(False),F1,[1,1])
run(constant(True),N.encode_formula([[(0,True)]]),[0],False) # lying rival; external O validation rejects
run(constant(True),(),[])
# Mixed genuine greedy decisions via fixed length-residue classifier on these
# exact two child instances. First negative x0 feasible; second negative x1 impossible.
F=N.encode_formula([[(0,True),(1,True)],[(0,False),(1,True)]])
print('mixed source raw length',len(F),flush=True)
# x0 negative child length n+15; next negative x1 adds18, distinguish mod4.
E=residue(4,(len(F)+15)%4)
W,M,qs=run(E,F,[0,1],True)
for j,Q in enumerate(qs):
    p=N.parse(E,5);S=N.Machine(Q,5,p[0],lambda s,a,w:p[1][N.scan_index(s,a,w)])
    S.run(1000)
    oracle=any(N.raw_verify(Q,x)for x in product((0,1),repeat=2))
    assert (S.s==p[0])==oracle
    print('actual mixed child independent source sign and brute Val',j,oracle,S.t,flush=True)
# Feed actual serialized W_e to independent A3326 stage if physically modest.
sys.path.insert(0,str(R/'C3321_C3328/A3326'))
import interp as O
# W with tens of thousands of states expands q² in general: do not allocate
# giant expanded loader on these fixtures. Actual historical code hash
# streamed above, native row table directly executed. Small old A3326 loader
# verified independently. No actual O enumeration of W_e yet.
