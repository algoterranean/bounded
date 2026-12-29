"""Historical Q exact capped clock recoding and code-only canonical rank header."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
# Standard finite interpreter of the bounded graph formula: stop once exceeding cap.
# This is NOT used as evidence of IΔ0 definability; the note invokes published graph.
def graph_value(b,i,T):
    if T==1:return T
    value=1
    for _ in range(i):
        value*=b
        if value>=T:return T
    return value
def rows(b,T,d):
    return tuple(graph_value(b,i,T) for i in range(d+1))
def graph_clock(b,T,d):
    return Q.mark([int(j==v) for v in rows(b,T,d) for j in range(T+1)])
def base_check(b,T,d):
    v=rows(b,T,d)
    assert v[0]==1 and all(y==min(T,b*x) for x,y in zip(v,v[1:]))
    return v[-1]==T
count=accepted=reject=0
for b,T,d in product(range(2,11),range(1,42),range(1,10)):
    ok=base_check(b,T,d)
    z=graph_clock(b,T,d)
    assert P.check_clock(b-2,T,d,z)==ok
    if ok:
        assert P.pack_clock(b-2,T,d)==z
        accepted+=1
    else:reject+=1
    count+=1
print('actual historical clock graph rows',count,'accepted',accepted,'unsaturated rejected',reject)
n=0
for B,b,k,t,d,M,c in product(range(2,5),range(2,10),range(1,4),range(1,9),range(1,5),range(1,7),range(1,4)):
    if b>B**k or not base_check(b,t,d):continue
    D=c*(k*d+M+1)
    for U in {1,t,M,B*t*M,min((B*t*M)**c,71), (B*t*M)**c}:
        if U>(B*t*M)**c:continue
        assert base_check(B,U,D)
        n+=1
print('arbitrary non-power base and code/degree overhead saturation checks',n)

def code_header(E):
    # The q and width carriers are derived from literal E before any raw or history.
    q=next(i for i,b in enumerate(E) if not b)
    b=(q+1).bit_length()
    rank=bytearray((s>>(b-1-j))&1 for s in range(q+2) for j in range(b))
    # Independently decode every literal table row by lookup against rank.
    lookup={tuple(rank[i*b:(i+1)*b]):i for i in range(q+2)}
    R=b+22
    assert len(E)==q+1+q*972*R+1
    table=[]
    for i in range(q*972):
        p=q+1+i*R
        dst=lookup[tuple(E[p:p+b])]
        actions=tuple(2*E[p+b+2*j]+E[p+b+2*j+1] for j in range(11))
        assert max(actions)<=2
        table.append(N.Row(dst,actions))
    return rank,(q,tuple(table))
# Actual physical code with q live states, always first-step NO.
# Syntactically formed unsatisfiable raw, so NO correct and dummy accepted.
F=Q.mark(N.encode_formula([[(0,0)],[(0,1)]]));raw=tuple(Q.unmark(F));b=len(raw)+2
bits=records=codebits=0
for q in (1,2,3,7,17,31):
    rr=tuple(N.Row(q+1,(0,)*5+(1,)*6) for _ in range(q*972))
    E=N.serialize(rr,q,5);rank,ep=code_header(E);assert ep==N.parse(E,5)
    M=N.Machine(raw,5,q,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
    H=[P.snap(M)];M.step();H.append(P.snap(M));assert M.s==q+1
    t=1;d=1;z=Q.packet(P.build(E,raw,H,d,None));old=Q.decode(E,F,Q.mark((1,)),z,ep)
    assert old.trace[:len(rank)]==rank and Q.qcheck(E,Q.mark((1,)),F,bytearray(),z,ep)
    # c=16, k=1, M=q+d+2: degree chosen from code/old d only; no raw history.
    D=16*(d+q+d+2+1)
    u=Q.mark((1,)*D)
    from dataclasses import replace
    new=replace(old,d=D,clock=graph_clock(b,t,D));z2=Q.packet(new)
    assert Q.qcheck(E,u,F,bytearray(),z2,ep)
    # Explicit size measure includes code, degree, raw and FULL Q physical bits.
    size=len(E)+len(u)+len(F)+len(z2)
    assert size>b and base_check(b,size,D)
    bits+=len(z)+len(z2);codebits+=len(E);records+=2
    print('q',q,'new degree',D,'paid code+record bits',size,'old/new Q bits',len(z),len(z2))
print('genuine historical Q packets',records,'bits',bits,'literal code bits',codebits)
