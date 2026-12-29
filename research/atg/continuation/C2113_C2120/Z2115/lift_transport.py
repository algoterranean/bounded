"""A2109 zero-defect relaxation ER specialization to actual original raw."""
from affine_er import *
from pathlib import Path
p=here.parents[1]/'C2105_C2112/A2109/syndrome.py'
ns={'__file__':str(p),'__name__':'z2115_lift'}
exec(p.read_text().split('\ntri=')[0],ns)
lift=ns['lift']

def specialize(n,C,AL,last):
    A=ER(n,C);P=A.P;low=(1<<n)-1
    inv={v:m for m,v in AL.fid.items()}
    def sl(l):return lit(A.form(inv[abs(l)]&low),int(l>0))
    def image(c):return frozenset(sl(l) for l in c)
    # Every lifted canonical definition instance projects to an actual
    # original canonical XOR relation (or zero unit), not an arbitrary axiom.
    gate_refs={}
    for M,(out,x,y,cs) in AL.gates.items():
        refs=A.refs(0) if M==0 else A.relation(inv[x]&low,inv[y]&low)
        for c in cs:
            d=image(c)
            if not taut(d):
                r=next((i for i in refs if P.lines[i]==d),None)
                if r is None:r=A.entail(refs,d)
                gate_refs[c]=r
    mapped=[]
    for c,d in zip(AL.P.lines,AL.P.data):
        q=image(c)
        if taut(q):mapped.append(None);continue
        tag,*x=d
        if tag=='input':
            r=P.index.get(q)
            if r is None:r=gate_refs[c]
        elif tag=='def':r=gate_refs[c]
        elif tag=='weak':
            r=mapped[x[0]];assert r is not None;r=weak(P,r,q)
        elif tag=='res':
            i,j,p=x;u,v=mapped[i],mapped[j]
            # Noninjective substitution: if one premise becomes tautology,
            # complementary mapped pivot is already in the non-taut resolvent,
            # so the other premise suffices by weakening. Both taut ⇒ target
            # taut (already skipped). Otherwise resolve then weaken alias
            # literals potentially removed with the pivot.
            if u is None:
                assert v is not None;r=weak(P,v,q)
            elif v is None:r=weak(P,u,q)
            else:r=weak(P,resolve(P,u,v,sl(p)),q)
        else:raise AssertionError(tag)
        assert r is not None and P.lines[r]==q
        mapped.append(r)
    r=mapped[last];assert r is not None and not P.lines[r]
    assert P.checked([frozenset()],[r]);A.extend(0)
    return A,r

def controls():
    # Original defect-only contradiction can become SAT after relaxation;
    # must not attempt negative proof transfer.
    C=[[(1,0)],[(2,0)],[(3,1)]]
    D,d=lift(C,2);z,w,AL,r,st=solve(2+d,D,3);assert z=='yes'
    print('actual lifted defect-only SAT, original UNSAT: no refutation transport')
    # Independent contradiction plus a large nonlocal defect block. Lifted
    # formulas remain UNSAT; exact specialized raw proof uses original
    # canonical XOR gates, not arbitrary lifted definitions.
    C=[[(1,0)],[(1,1)],[(2,0)],[(3,0)]]
    D,d=lift(C,2);z,w,AL,r,st=solve(2+d,D,3);assert z=='no' and st['defect']==0
    A,k=specialize(2,C,AL,r)
    print('actual relaxed UNSAT specialized original ER', 'added coordinates',d,'lift rows',len(AL.P.lines),'original rows',len(A.P.lines),'goal',k)
    # Random actual lifted UNSAT specialization; compare original semantic
    # truth, and always verify proof of original raw empty after substitution.
    from random import Random
    rng=Random(2116);neg=0;pos=0;rows=0
    for _ in range(35):
        n=3;C=[[(rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(0,4))] for i in range(rng.randrange(1,5))]
        D,d=lift(C,n);z,w,AL,r,st=solve(n+d,D,5)
        assert st['defect']==0 and z!='unknown'
        if z=='no':
            A,k=specialize(n,C,AL,r);neg+=1;rows+=len(A.P.lines)
            assert not any(all(any((x&v).bit_count()%2==b for v,b in c) for c in C) for x in range(1<<n))
        else:pos+=1
    print('35 lifted exact proof specialization controls',neg,'transported negative',pos,'relaxed SAT',rows,'original ER rows')
if __name__=='__main__':controls()
