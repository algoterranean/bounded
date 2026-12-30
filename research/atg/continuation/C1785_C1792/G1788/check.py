from itertools import product
from collections import Counter
from random import Random
rng=Random(1788)
def gate(x,g):
    y=list(x); target,ctrl=g
    y[target]^=all(x[c] for c in ctrl)
    return tuple(y)
def run(x,gs):
    trace=[x]
    for g in gs:trace.append(gate(trace[-1],g))
    return trace
def raw(m,gs,S):
    def v(k,i):return 1+k*m+i
    C=[]
    for k,(tar,ctrl) in enumerate(gs):
        inds=[tar]+list(ctrl)
        for i in range(m):
            if i!=tar:C.extend([[-v(k,i),v(k+1,i)],[v(k,i),-v(k+1,i)]])
        for bits in product([0,1],repeat=len(inds)+1):
            out=bits[0]^all(bits[1:-1])
            if bits[-1]!=out:
                variables=[v(k,i) for i in inds]+[v(k+1,tar)]
                C.append([a if b==0 else -a for a,b in zip(variables,bits)])
    C.append([v(len(gs),i) for i in S]) # residual OR
    return C
def marked_sat(C,tr):
    w=[None]+[b for row in tr for b in row]
    return all(any(w[abs(l)]==(l>0) for l in c) for c in C)
charts=states=mixes=0
for _ in range(800):
    m=rng.randint(3,6)
    gs=[]
    for k in range(rng.randint(1,8)):
        target=rng.randrange(m)
        ctrls=tuple(rng.sample([i for i in range(m) if i!=target],rng.randrange(3)))
        gs.append((target,ctrls))
    S=tuple(sorted(rng.sample(range(m),rng.randint(1,m))))
    C=raw(m,gs,S)
    groups={}
    for x in product([0,1],repeat=m):
        tr=run(x,gs); y=tr[-1]
        assert run(y,list(reversed(gs)))[-1]==x
        a=tuple(y[i] for i in S)
        assert marked_sat(C,tr)==any(a)
        states+=1
        if not any(a):continue
        free=[i for i in range(m) if i not in S]
        law=Counter()
        for z in product([0,1],repeat=len(free)):
            yp=list(y)
            for i,b in zip(free,z):yp[i]=b
            xp=run(tuple(yp),list(reversed(gs)))[-1]
            tp=run(xp,gs)
            assert marked_sat(C,tp)
            assert tuple(tp[-1][i] for i in S)==a
            law[tuple(tp)]+=1
            mixes+=1
        assert a not in groups or groups[a]==law
        groups[a]=law
    assert len(groups)<=2**len(S)
    charts+=1
# Finite orbit/count & hidden coordinate reduction sanity.
cases=0
for t in range(1,9):
    B=list(product([0,1],repeat=t))
    for _ in range(100):
        q=rng.randint(1,len(B))
        labels=[rng.randrange(q) for _ in B]
        outs=[rng.choice(B) for _ in range(q)]
        mismatch=0; hits=0
        for b,c in zip(B,labels):
            dif=sum(x!=y for x,y in zip(b,outs[c]))
            mismatch+=dif>0;hits+=dif
        assert len(B)-mismatch<=q
        assert hits>=mismatch
        cases+=1
print(f'{charts} reversible actual CNF charts, {states} marked trace/inverse checks, {mixes} exact orbit sampler checks; {cases} finite orbit-count / hidden-coordinate checks')
