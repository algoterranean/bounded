"""Literal finite actual raw-key checker for the theorem's control only.
Generic g/h interpreter and self-code loader are inherited, not implemented here.
"""
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
YES='Y'; NO='N'
def next_state(A,s,a):
    tag=s[0]
    if tag=='begin':return (('cmp',0,0),2) if A else (NO,1)
    if tag=='rew':return (('cmp',s[1],0),2) if a==0 else (s,0)
    _,i,j=s;raw,yes=A[i]
    def fail():return (('rew',i+1),0) if i+1<len(A) else (NO,1)
    if j==len(raw):return (YES if yes else NO,1) if a==3 else fail()
    return (('cmp',i,j+1),2) if a==raw[j]+1 else fail()
def compile_catalogue(A,tail=()):
    A=tuple((tuple(Q.unmark(F)),yes) for F,yes,w in A)
    assert all(raw is not None for raw,yes in A)
    names=[('begin',)];ids={names[0]:0}
    for s in names:
        for a in range(4):
            d,_=next_state(A,s,a)
            if d not in (YES,NO) and d not in ids:
                ids[d]=len(names);names.append(d)
    # Deliberate unreachable states encode unused literal tail bits:
    # physical code changes, but tested old-key semantics stay stable.
    q=len(names)+len(tail);rs=[]
    for s in names:
        for a in range(4):
            d,m=next_state(A,s,a)
            row=N.Row(q if d==YES else q+1 if d==NO else ids[d],(0,)*5+(m,)+(1,)*5)
            rs.extend([row]*243)
    for bit in tail:
        row=N.Row(q if bit else q+1,(0,)*5+(1,)+(1,)*5)
        rs.extend([row]*972)
    rs=tuple(rs);E=N.serialize(rs,q,5)
    assert N.parse(E,5)==(q,rs)
    u=Q.mark((1,)*(2+(2*len(A)+4).bit_length()))
    return E,(q,rs),u
def run(E,ep,u,A,F):
    raw=Q.unmark(F);q,rs=ep
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    hist=[P.snap(M)]
    while M.s<q:
        M.step();hist.append(P.snap(M))
        assert M.t<=2*(len(A)+2)*(len(raw)+2)+1
    selected=next(((yes,w) for key,yes,w in A if tuple(key)==tuple(F)),(False,None))
    yes,w=selected
    assert (M.s==q)==yes
    if yes:assert Q.val(F,Q.mark(w))
    z=bytes(Q.packet(P.build(E,raw,hist,len(Q.unmark(u)),w if yes else None)))
    assert Q.qcheck(E,u,F,b'',z,ep)
    return z
def key(w):return bytes(Q.mark(N.encode_formula([[(i,b)] for i,b in enumerate(w)])))
