from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1578)
def W(n):return list(product((0,1),repeat=n))
def mv(A,x):return tuple(sum(a*b for a,b in zip(r,x))%2 for r in A)
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def sat(F,x):return all(any(x[j]==p for j,p in c) for c in F)
def span(rows,n):return {tuple(sum(x[j]*b for x,b in zip(rows,a))%2 for j in range(n)) for a in W(len(rows))}
def rank(A):return (len(span(A,len(A[0]))).bit_length()-1) if A else 0
def affine_eq(S,n):
    if not S:return [(tuple(0 for _ in range(n)),1)]
    x=S[0];D=[add(y,x) for y in S]
    return [(a,mv([a],x)[0]) for a in W(n) if all(not mv([a],y)[0] for y in D)]
def ok(H,x):return all(mv([a],x)[0]==b for a,b in H)
def consistent(H,n):return any(ok(H,x) for x in W(n))
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
local=transport=raw=aux=dag=cover=0
for _ in range(140):
    n=3;m=3
    F=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5))]
    F.append(((n-1,0),(n-1,1)))
    C=[]
    for cl in F:
        S=[x for x in W(n) if sat([cl],x)];C.extend(affine_eq(S,n));local+=1
    rawA=Nw.encode_formula(F)
    old=[x for x in W(n) if Nw.raw_verify(rawA,x)]
    assert all(ok(C,x) for x in old)
    K=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5))]
    K.append(((m-1,0),(m-1,1)));rawK=Nw.encode_formula(K)
    T=[rng.choice(W(n)) for _ in range(m)];b=rng.choice(W(m))
    guard=all(not consistent(C+[(T[i],1-p^b[i]) for i,p in D],n) for D in K)
    assert guard==all(sat(K,add(mv(T,x),b)) for x in W(n) if ok(C,x));transport+=1
    if guard:
        for x in old:assert Nw.raw_verify(rawK,add(mv(T,x),b));raw+=1
    # Actual auxiliary consistency iff projected constraints on all candidate x.
    q=3;s=2;AX=[rng.choice(W(n)) for _ in range(q)];B=[rng.choice(W(s)) for _ in range(q)];d=rng.choice(W(q))
    L=[l for l in W(q) if not any(mv(list(zip(*B)),l))]
    for x in W(n):
        rhs=add(d,mv(AX,x))
        assert (not any(mv(L,rhs)))==any(mv(B,z)==rhs for z in W(s));aux+=1
    # DAG with branch by x0, merge back to C, then branch x1; local invariants checked.
    nodes=[C,C+[((1,0,0),0)],C+[((1,0,0),1)],C,C+[((0,1,0),0)],C+[((0,1,0),1)]]
    for i,j,Hedge in [(0,1,[((1,0,0),0)]),(0,2,[((1,0,0),1)]),(1,3,[]),(2,3,[]),(3,4,[((0,1,0),0)]),(3,5,[((0,1,0),1)])]:
        assert all(not ok(nodes[i]+Hedge,x) or ok(nodes[j],x) for x in W(n));dag+=1
    for x in old:assert ok(nodes[1+x[0]],x) and ok(nodes[3],x) and ok(nodes[4+x[1]],x);cover+=1
print(f"local affine clause hulls {local}; clause transport guards {transport}; raw transported witnesses {raw}; auxiliary projection {aux}; DAG edges {dag}; actual covers {cover}")
