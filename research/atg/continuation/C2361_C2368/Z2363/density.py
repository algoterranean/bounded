"""Actual native threshold sampler, using unsimplified historical Val scan."""
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc, initial,describe_step,compile_portfolio,run_portfolio
YES='Y';NO='N'
def compile_density(A,need):
    A=tuple(tuple(w) for w in A);assert A and 1<=need<=len(A)
    start=('begin',)
    def step(s,a):
        if s[0]=='begin':return ('scan',0,0,initial(0)),2
        if s[0]=='rew':
            _,i,c=s
            return (('scan',i,c,initial(0)),2) if a==0 else (s,0)
        _,i,c,parser=s
        d,m=describe_step((A[i],),parser,a)
        if d not in (YES,NO):return ('scan',i,c,d),m
        hit=int(d==YES);new=c+hit
        if i+1==len(A):return (YES if new>=need else NO),1
        return ('rew',i+1,new),0
    names=[start];ids={start:0}
    for s in names:
        for a in range(4):
            d,_=step(s,a)
            if d not in (YES,NO) and d not in ids:ids[d]=len(names);names.append(d)
    q=len(names);rs=[]
    for s in names:
        for a in range(4):
            d,m=step(s,a)
            row=N.Row(q if d==YES else q+1 if d==NO else ids[d],(0,)*5+(m,)+(1,)*5)
            rs.extend([row]*243)
    E=N.serialize(tuple(rs),q,5);ep=N.parse(E,5);assert ep==(q,tuple(rs))
    u=Q.mark((1,)*(2+(2*len(A)+2).bit_length()))
    return E,ep,u
def run_density(E,ep,u,A,need,F,full=True):
    q,rs=ep;raw=Q.unmark(F)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    hist=[P.snap(M)]
    while M.s<q:
        M.step();hist.append(P.snap(M))
        assert M.t<=2*len(A)*(len(raw)+2)+1
    hits=[i for i,w in enumerate(A) if Q.val(F,Q.mark(w))]
    assert (M.s==q)==(len(hits)>=need)
    if not full:return None,hits,M.t
    w=A[hits[0]] if M.s==q else None
    z=Q.packet(P.build(E,raw,hist,len(Q.unmark(u)),w))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    # Actual physical acceptance/check clock irrespective of interpretation.
    c=Q.decode(E,F,u,z,ep)
    assert c and P.check_trace(E,F,c.t,c.trace,c.yes,ep) and P.check_clock(len(raw),c.t,c.d,c.clock)
    return z,hits,M.t
def certificate(F,A,seed_indices,need):
    return len(seed_indices)==len(set(seed_indices)) and len(seed_indices)>=need and all(
        0<=i<len(A) and Q.val(F,Q.mark(A[i])) for i in seed_indices)
