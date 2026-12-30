"""Literal historical parity-to-CNF projection and actual native
parity-machine packed traces. No hypothetical SAT solver instantiated."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
P=Q.P

def native_formula(x):
    n=len(x)
    # Variables x[0:n] followed by p[0:n+1], with p0=false, pn=true.
    clauses=[((i,b),) for i,b in enumerate(x)]+[((n,0),),((2*n,1),)]
    for i in range(n):
        a=n+i;b=i;c=n+i+1
        for u,v,w in product((0,1),repeat=3):
            if w != (u^v):clauses.append(((a,1-u),(b,1-v),(c,1-w)))
    return bytes(Q.mark(N.encode_formula(tuple(clauses))))

def forced(x):
    y=[0]
    for b in x:y.append(y[-1]^b)
    return tuple(x)+tuple(y)

raw=0;projection=0;positive=0
for n in range(1,7):
    base=native_formula([0]*n)
    sub=[native_formula([int(i==j) for i in range(n)]) for j in range(n)]
    changed=[]
    for i,b in enumerate(base):
        varies=[j for j,F in enumerate(sub) if F[i]!=b]
        assert len(varies)<=1
        changed.append(varies[0] if varies else None)
    for x in product((0,1),repeat=n):
        F=native_formula(x)
        assert len(F)==len(base)
        for i,b in enumerate(base):
            assert F[i]==(b if changed[i] is None else b^x[changed[i]])
            projection+=1
        w=forced(x);truth=bool(sum(x)%2)
        assert bool(Q.val(F,bytes(Q.mark(w))))==truth
        # All possible prefix values checked for fixed external x; input
        # unit clauses additionally rule out any other x values.
        count=0
        for p in product((0,1),repeat=n+1):
            v=bool(Q.val(F,bytes(Q.mark(x+p))))
            assert v==(truth and tuple(x)+tuple(p)==w)
            count+=int(v);raw+=1
        assert count==int(truth);positive+=count
print("actual historical marked raw projection bit checks",projection)
print("actual historical Val checks",raw,"satisfiable unique witness cases",positive)

# Genuine native 5-tape decision code for parity of the raw input,
# with fixed two live states and terminal YES/NO states q,q+1.
q=2;rows=[]
for s in range(q):
    for a in range(4):
        for w in product((0,1,2),repeat=5):
            # scan start=0, bit0=1, bit1=2, end=3
            dest=q if a==3 and s else q+1 if a==3 else s^(a==2)
            rows.append(N.Row(dest,tuple(w)+(1 if a==3 else 2,)+(1,)*5))
E=N.serialize(rows,q,5);parsed=N.parse(E,5);assert parsed
_,table=parsed
checks=0;totalrows=0
for n in range(7):
    for x in product((0,1),repeat=n):
        M=N.Machine(x,5,q,lambda st,a,w:table[N.scan_index(st,a,w)])
        hist=[P.snap(M)]
        while M.s<q:
            M.step();hist.append(P.snap(M))
        T=len(hist)-1;yes=bool(sum(x)%2)
        assert T==n+2 and (M.s==q)==yes
        W=P.pack(E,x,hist);assert P.check_trace(E,Q.mark(x),T,W,yes,parsed)
        Wclock=P.pack_clock(n,T,1);assert P.check_clock(n,T,1,Wclock)
        assert not P.check_trace(E,Q.mark(x),T,W,not yes,parsed)
        checks+=1;totalrows+=T+1
print("literal historical native parity packed traces",checks,"rows",totalrows,"opposite polarity rejections",checks)
