#!/usr/bin/env python3
"""R542 logarithmic monomial filtration and genuine shortest escape controls."""
from itertools import combinations,product
from random import Random
from monorig534 import actual_cube,gate_values
from forced520 import cnf,V

def add(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:B[k]=x;return True
        x^=B[k]
    return False
def inside(B,x):return not add(dict(B),x)
def rank(xs):
    B={}
    for x in xs:add(B,x)
    return len(B)
def mons(q):return [I for d in range(q+1) for I in combinations(range(q),d)]
def values(X,q):return [sum(1<<j for j,x in enumerate(X) if x>>i&1) for i in range(q)]
def val(I,C,N):
    x=(1<<N)-1
    for i in I:x&=C[i]
    return x
def filtration(C,N,H,patterns):
    q=len(C);base={};out=[];escape=None
    for d in range(patterns.bit_length()):
        candidates=[()] if d==0 else sorted({tuple(sorted(set(I)|{j})) for I,_ in out if len(I)==d-1 for j in range(q) if j not in I})
        for I in candidates:
            v=val(I,C,N)
            if add(base,v):
                out.append((I,v))
                if escape is None and not inside(H,v):escape=I,v
        if len(base)==patterns:break
    assert len(base)==patterns
    return out,escape

def run(C,N,H,patterns):
    out,esc=filtration(C,N,H,patterns)
    brute=[];basis={};exact=None
    for I in mons(len(C)):
        v=val(I,C,N)
        if add(basis,v):brute.append((I,v))
        if exact is None and not inside(H,v):exact=I,v
    assert out==brute and (None if esc is None else len(esc[0]))==(None if exact is None else len(exact[0]))
    M={I for I,_ in out};assert all(tuple(A) in M for I in M for k in range(len(I)+1) for A in combinations(I,k))
    assert max(map(len,M))<=patterns.bit_length()-1
    return esc

def main():
    A=actual_cube(False);t=sorted(A);X=[A[j] for j in t];Z=[A[j]|(gate_values(j,6,2)<<3) for j in t];N=len(X)
    joint=values(Z,24);H={}
    for q in range(3):
        for I in combinations(range(24),q):add(H,val(I,joint,N))
    assert len(H)==57
    E=run(values(X,3),N,H,len(set(X)));assert E and len(E[0])==3
    # Fixture selected verifier clauses are old-name units; add redundant tautology and duplicate.
    clauses=[[1],[2],[3],[1,-1],[1]];C=[]
    for c in clauses:
        m=max(map(abs,c));formula=cnf([c]);C.append(sum(1<<j for j,a in enumerate(X) if V(formula,''.join(str((a>>i)&1) for i in range(m)))))
    pattern=len({sum(((v>>i)&1)<<j for j,v in enumerate(C)) for i in range(N)});F=run(C,N,H,pattern);assert F and len(F[0])==3
    # Actual dependence support: find span of joint rows with known y, inconsistent augmented rank.
    tuples=[I for d in range(3) for I in combinations(range(24),d)];features=[sum(all(z>>i&1 for i in I)<<j for j,I in enumerate(tuples)) for z in Z];p=len(tuples)
    for esc in (E,F):
        assert rank(x|(((esc[1]>>i)&1)<<p) for i,x in enumerate(features))==58
        assert esc[1]!=0
    rng=Random(542);tests=240;short=clauseshort=small=0
    for _ in range(tests):
        m=rng.randrange(1,8);B=rng.randrange(1,16);b=rng.randrange(1,4);X=[rng.randrange(1<<m) for _ in range(B)];N=len(set(X));C=values(X,m)
        # Joint source features include old bits plus actual arbitrary other bits.
        Z=[x|(rng.randrange(4)<<m) for x in X];J=values(Z,m+2);H={}
        for I in mons(m+2):
            if len(I)<=b:add(H,val(I,J,B))
        E=run(C,B,H,N)
        if N<2**(b+1):assert E is None;small+=1
        if E:
            q=len(E[0]);assert b+1<=q<=N.bit_length()-1;short+=1
            # Exhaustively check no shorter signed conjunction escapes.
            for d in range(q):
                for I in combinations(range(m),d):
                    for signs in product((0,1),repeat=d):
                        v=(1<<B)-1
                        for j,s in zip(I,signs):v &= C[j] if s else ((1<<B)-1)^C[j]
                        assert inside(H,v)
        # Clause truth bits arbitrary signed original clauses, exact minimum subset.
        W=[]
        for _ in range(rng.randrange(1,8)):
            v=0
            for _ in range(rng.randrange(1,4)):
                j=rng.randrange(m);v|=C[j] if rng.randrange(2) else ((1<<B)-1)^C[j]
            W.append(v)
        Nw=len({sum(((v>>i)&1)<<j for j,v in enumerate(W)) for i in range(B)})
        Q=run(W,B,H,Nw);clauseshort+=Q is not None
    print(f'R542: 64 actual monomial-gate native histories; true minimal 3-unit and 3-actual-clause fixture escapes, rank57→58; {tests} exhaustive filtrations ({short} unit escapes, {clauseshort} clause escapes, {small} small-image automatic coverage).')
if __name__=='__main__':main()
