"""Actual fixed native low-maximum-width truth branch + separate high portfolio.
No interpreter or satisfiability oracle in the physical source.
"""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P

YES='Y'; NO='N'
def initial(i):
    # tag, slot, grammar mode, sign, clause-hit, seen-high, strokes, token-offset, token-bits
    return ('s',i,0,0,False,False,0,0,0)

def describe_step(A,B,L,s,a):
    """(symbolic next, input move). Work tapes remain zero."""
    tag=s[0]
    if tag=='begin':return (('gate',0,0,0),2)
    if tag=='gate':
        _,c,k,t=s
        if a==3:return (('rew',0),0)
        if a==0:return (NO,1)
        k+=1;t=2*t+a-1
        if k<3:return (('gate',c,k,t),2)
        c=c+1 if t==4 else 0
        if c>B:return (('rew',L),0) if L<len(A) else (NO,1)
        return (('gate',c,0,0),2)
    if tag=='rew':
        i=s[1]
        return (initial(i),2) if a==0 else (s,0)
    _,i,m,sg,h,seen,c,k,t=s
    w=A[i]
    def fail():return (('rew',i+1),0) if i+1<(L if i<L else len(A)) else (NO,1)
    if a==0:return fail()
    if a==3:
        return (YES,1) if not k and m==0 and (not w or seen) else fail()
    b=a-1;k+=1;t=2*t+b
    if k<3:return (('s',i,m,sg,h,seen,c,k,t),2)
    if m==0:
        if t!=0:return fail()
        m=1;h=False
    elif m==1:
        if t==1:
            if not h:return fail()
            m=0;h=False
        elif t in (2,3):m=2;sg=int(t==2);c=0
        else:return fail()
    elif m==2:
        if t==4 and c<len(w):c+=1
        elif t==5 and c>0:
            h=h or w[c-1]==sg;seen=seen or c==len(w);m=1;sg=0;c=0
        else:return fail()
    else:raise AssertionError(m)
    return (('s',i,m,sg,h,seen,c,0,0),2)

def compile_hybrid(high,B=1,verify_code=True):
    low=tuple(w for m in range(B+1) for w in product((0,1),repeat=m))
    L=len(low)
    A=low+tuple(tuple(w) for w in high)
    assert all(all(b in (0,1) for b in w) for w in A)
    start=('begin',)
    names=[start];ids={start:0}
    for s in names:
        for a in range(4):
            d,_=describe_step(A,B,L,s,a)
            if d not in (YES,NO) and d not in ids:
                ids[d]=len(names);names.append(d)
    q=len(names);rs=[]
    for s in names:
        for a in range(4):
            d,m=describe_step(A,B,L,s,a)
            row=N.Row(q if d==YES else q+1 if d==NO else ids[d],(0,)*5+(m,)+(1,)*5)
            rs.extend([row]*243)
    rs=tuple(rs);E=N.serialize(rs,q,5)
    if verify_code:assert N.parse(E,5)==(q,rs)
    # At most 2C(n+2)+1 actual physical steps; this degree is independent of the raw query.
    degree=2+(2*len(A)+6).bit_length()
    return E,(q,rs),Q.mark((1,)*degree),A,L

def run_hybrid(E,ep,u,A,L,B,F,full=True):
    F=tuple(F)
    if Q.unmark(F) is None:
        assert Q.qcheck(E,u,F,bytearray(),bytearray(),ep)
        return bytearray(),None,0
    raw=tuple(Q.unmark(F));q,rs=ep
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:
        M.step();rows.append(P.snap(M))
        assert M.t<=2*(len(A)+2)*(len(raw)+2)+1
    count=width=0
    for j in range(0,len(raw)-2,3):
        tok=4*raw[j]+2*raw[j+1]+raw[j+2]
        count=count+1 if tok==4 else 0;width=max(width,count)
    eligible=A[:L] if width<=B else A[L:]
    witness=next((w for w in eligible if Q.val(F,Q.mark(w))),None)
    assert (M.s==q)==(witness is not None)
    if not full:return None,witness,M.t
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),witness))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,witness,M.t

def enc(cnf):return tuple(Q.mark(N.encode_formula(cnf)))
