"""Actual public-frozen clock compiler: two private source tapes + copied raw input."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
YES='Y';NO='N'
def exact_T(m,k):
    assert m>=2 and k>=1
    return (2*m+3)+3+sum(3*m**j+4*m+4 for j in range(1,k+1))+2*m**(k-1)+2+m**k+1

def compile_private(k,src_names,src_step):
    assert k>=1
    states=[('copy',i) for i in range(3)]+[('init',i) for i in range(3)]
    states += [('phase',j,p) for j in range(k) for p in ('start','loop','copy','rewsrc','rewdest','rewinput')]
    states += [('clear',i) for i in range(2)]
    states += [('sim',s,boundary) for s in src_names for boundary in (0,3)]
    states += [('idle',0),('idle',1)]
    ids={s:i for i,s in enumerate(states)};q=len(states)
    assert len(ids)==q;clock=k%2;spare=1-clock
    def descend(s,a,w):
        wr=list(w);mv=[1]*5;im=1
        def result(dst):return dst,tuple(wr)+(im,)+tuple(mv)
        if s[0]=='copy':
            i=s[1]
            if i==0:
                wr[4]=2;mv[2]=2;im=2
                return result(('copy',1))
            if i==1:
                if a in (1,2):wr[2]=a;mv[2]=2;im=2;return result(s)
                if a==3:mv[2]=0;return result(('copy',2))
                return result(NO)
            if w[2] in (1,2):mv[2]=0;return result(s)
            return result(('init',0)) # actual public marker, raw tape already frozen
        if s[0]=='init':
            i=s[1]
            if i==0:wr[0]=wr[1]=2;mv[0]=mv[1]=2;dst=('init',1)
            elif i==1:wr[0]=1;mv[0]=2;dst=('init',2)
            else:wr[0]=2;mv[0]=0;dst=('phase',0,'start')
            return result(dst)
        if s[0]=='phase':
            _,j,p=s;src=j%2;dst=1-src
            def ph(p):return ('phase',j,p)
            if p=='start':mv[2]=2;return result(ph('loop'))
            if p=='loop':
                if w[2] in (1,2):return result(ph('copy'))
                if w[2]==0:wr[dst]=2;mv[dst]=0;mv[2]=0;return result(ph('rewdest'))
                return result(NO)
            if p=='copy':
                if w[src]==1:wr[dst]=1;mv[src]=mv[dst]=2;return result(s)
                if w[src]==2:mv[src]=0;return result(ph('rewsrc'))
                return result(NO)
            if p=='rewsrc':
                if w[src]==1:mv[src]=0;return result(s)
                if w[src]==2:mv[src]=2;mv[2]=2;return result(ph('loop'))
                return result(NO)
            if p=='rewdest':
                if w[dst]==1:mv[dst]=0;return result(s)
                if w[dst]==2:mv[dst]=2;return result(ph('rewinput'))
                return result(NO)
            if p=='rewinput':
                if w[2] in (1,2):mv[2]=0;return result(s)
                return result(('phase',j+1,'start') if j+1<k else ('clear',0))
        if s[0]=='clear':
            if s[1]==0:
                if w[spare]==1:wr[spare]=0;mv[spare]=2;return result(s)
                if w[spare]==2:wr[spare]=0;mv[spare]=0;return result(('clear',1))
                return result(NO)
            if w[spare]==0:mv[spare]=0;return result(s)
            if w[spare]==2:wr[spare]=0;return result(('sim',src_names[0],0))
            return result(NO)
        # public tape4 + physical input head never change after marker.
        if w[clock]==2:
            return result(YES if s==('idle',1) else NO)
        if w[clock]!=1:return result(NO)
        mv[clock]=2
        if s[0]=='idle':return result(s)
        _,st,boundary=s
        v=w[2] if w[2] in (1,2) else boundary
        dest,ww,m_in,m_work=src_step(st,v,(w[spare],w[3]))
        wr[spare],wr[3]=ww;mv[spare],mv[3]=m_work
        # Virtual copied-input left/right zero markers disambiguated by
        # last inward/outward direction; clamp like historical raw input.
        if v==0 and m_in==0:m_in=1
        if v==3 and m_in==2:m_in=1
        mv[2]=m_in
        b=0 if m_in==0 else 3 if m_in==2 else boundary
        return result(('idle',int(dest)) if isinstance(dest,bool) else ('sim',dest,b))
    rows=[]
    for s in states:
        for a in range(4):
            for w in product(range(3),repeat=5):
                d,act=descend(s,a,w)
                rows.append(N.Row(q if d==YES else q+1 if d==NO else ids[d],act))
    rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,rows)
    u=Q.mark((1,)*(k+8))
    return E,ep,u,ids[('init',0)]

def run(E,ep,u,mark,F,k,full=True,assignment=None):
    q,rs=ep;raw=Q.unmark(F);m=len(raw);T=exact_T(m,k)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    prefix=[P.snap(M)]
    rows=[P.snap(M)] if full else None
    while M.s!=mark:
        M.step();prefix.append(P.snap(M))
        assert M.s<q
        if rows is not None:rows.append(P.snap(M))
    assert M.t==2*m+3
    before=P.snap(M)
    while M.s<q:
        M.step();after=P.snap(M)
        assert after[2]==before[2] and after[3][4]==before[3][4] and after[4][4]==before[4][4]
        if rows is not None:rows.append(after)
        assert M.t<=T
    assert M.t==T and T<=(m+2)**len(Q.unmark(u))
    yes=M.s==q
    if not full:return None,prefix,yes,T
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),assignment if yes else None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,prefix,yes,T
