"""Actual historical frozen-public private multi-stage clock.
Stage source returns Y,N,MISS; unknown/live at clock end => MISS.
"""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
Y='Y';NO='N';MISS='MISS'
def stage_time(m,k):
    assert m>=2 and k>=1
    return 3+sum(3*m**j+4*m+4 for j in range(1,k+1))+2*m**(k-1)+2+m**k+1
def elapsed(m,ks,stop):
    return 2*m+3+sum(stage_time(m,k)+(5*m**k+5 if i<stop else 0) for i,k in enumerate(ks[:stop+1]))
def compile_stages(ks,sources):
    assert len(ks)==len(sources)>0 and all(k>=1 for k in ks)
    states=[('pre',i) for i in range(3)]
    for i,(k,(names,step)) in enumerate(zip(ks,sources)):
        states += [('init',i,j) for j in range(3)]
        states += [('phase',i,j,p) for j in range(k) for p in ('start','loop','copy','rewsrc','rewdest','rewinput')]
        states += [('clear',i,j) for j in range(2)]
        states += [('sim',i,s,b) for s in names for b in (0,3)]
        states += [('idle',i,b) for b in (Y,NO,MISS)]
        states += [('reset',i,p) for p in ('left','right','back','erase','rewind')]
    ids={s:i for i,s in enumerate(states)};q=len(states);assert len(ids)==q
    def desc(s,a,w):
        wr=list(w);mv=[1]*5;im=1
        def ret(d):return d,tuple(wr)+(im,)+tuple(mv)
        if s[0]=='pre':
            v=s[1]
            if v==0:wr[4]=2;mv[2]=2;im=2;return ret(('pre',1))
            if v==1:
                if a in (1,2):wr[2]=a;mv[2]=2;im=2;return ret(s)
                if a==3:mv[2]=0;return ret(('pre',2))
                return ret(NO)
            if w[2] in (1,2):mv[2]=0;return ret(s)
            return ret(('init',0,0))
        i=s[1];k=ks[i];clock=k%2;spare=1-clock;names,step=sources[i]
        if s[0]=='init':
            v=s[2]
            if v==0:wr[0]=wr[1]=2;mv[0]=mv[1]=2;return ret(('init',i,1))
            if v==1:wr[0]=1;mv[0]=2;return ret(('init',i,2))
            wr[0]=2;mv[0]=0;return ret(('phase',i,0,'start'))
        if s[0]=='phase':
            _,i,j,p=s;src=j%2;dst=1-src
            def ph(p):return ('phase',i,j,p)
            if p=='start':mv[2]=2;return ret(ph('loop'))
            if p=='loop':
                if w[2] in (1,2):return ret(ph('copy'))
                wr[dst]=2;mv[dst]=0;mv[2]=0;return ret(ph('rewdest'))
            if p=='copy':
                if w[src]==1:wr[dst]=1;mv[src]=mv[dst]=2;return ret(s)
                if w[src]==2:mv[src]=0;return ret(ph('rewsrc'))
                return ret(NO)
            if p=='rewsrc':
                if w[src]==1:mv[src]=0;return ret(s)
                if w[src]==2:mv[src]=2;mv[2]=2;return ret(ph('loop'))
                return ret(NO)
            if p=='rewdest':
                if w[dst]==1:mv[dst]=0;return ret(s)
                if w[dst]==2:mv[dst]=2;return ret(ph('rewinput'))
                return ret(NO)
            if p=='rewinput':
                if w[2] in (1,2):mv[2]=0;return ret(s)
                return ret(('phase',i,j+1,'start') if j+1<k else ('clear',i,0))
        if s[0]=='clear':
            if s[2]==0:
                if w[spare]==1:wr[spare]=0;mv[spare]=2;return ret(s)
                if w[spare]==2:wr[spare]=0;mv[spare]=0;return ret(('clear',i,1))
                return ret(NO)
            if w[spare]==0:mv[spare]=0;return ret(s)
            if w[spare]==2:wr[spare]=0;return ret(('sim',i,names[0],0))
            return ret(NO)
        if s[0]=='reset':
            phase=s[2]
            if phase=='left':
                if w[clock]==1:
                    mv[clock]=0;mv[spare]=mv[3]=mv[2]=0
                    wr[spare]=wr[3]=0;return ret(s)
                mv[clock]=2;return ret(('reset',i,'right'))
            if phase=='right':
                wr[spare]=wr[3]=0
                if w[clock]==1:mv[clock]=mv[spare]=mv[3]=2;return ret(s)
                mv[clock]=mv[spare]=mv[3]=0;return ret(('reset',i,'back'))
            if phase=='back':
                if w[clock]==1:mv[clock]=mv[spare]=mv[3]=0;return ret(s)
                mv[clock]=2;return ret(('reset',i,'erase'))
            if phase=='erase':
                wr[clock]=0
                if w[clock]==1:mv[clock]=2;return ret(s)
                mv[clock]=0;return ret(('reset',i,'rewind'))
            if phase=='rewind':
                if w[clock]==0:mv[clock]=0;return ret(s)
                wr[clock]=0;return ret(('init',i+1,0) if i+1<len(ks) else NO)
        if w[clock]==2:
            b=s[2] if s[0]=='idle' else MISS
            if b in (Y,NO):return ret(b)
            if i+1==len(ks):return ret(NO)
            mv[clock]=0;return ret(('reset',i,'left'))
        if w[clock]!=1:return ret(NO)
        mv[clock]=2
        if s[0]=='idle':return ret(s)
        _,i,st,b=s
        v=w[2] if w[2] in (1,2) else b
        d,ww,im2,mm=step(st,v,(w[spare],w[3]))
        wr[spare],wr[3]=ww;mv[spare],mv[3]=mm
        if v==0 and im2==0:im2=1
        if v==3 and im2==2:im2=1
        mv[2]=im2;nb=0 if im2==0 else 3 if im2==2 else b
        return ret(('idle',i,d) if d in (Y,NO,MISS) else ('sim',i,d,nb))
    rows=[]
    for s in states:
        for a in range(4):
            for w in product(range(3),repeat=5):
                d,act=desc(s,a,w);rows.append(N.Row(q if d==Y else q+1 if d==NO else ids[d],act))
    E=N.serialize(tuple(rows),q,5);ep=N.parse(E,5);assert ep==(q,tuple(rows))
    u=Q.mark((1,)*(max(ks)+12+len(ks)))
    return E,ep,u,ids
def native(E,ep,u,ids,F,ks,full,w=None):
    q,rs=ep;raw=Q.unmark(F);m=len(raw)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)] if full else None;prefix=[P.snap(M)]
    while M.s!=ids[('init',0,0)]:
        M.step();prefix.append(P.snap(M))
        if rows is not None:rows.append(P.snap(M))
    assert M.t==2*m+3
    first=prefix[-1];idx=0
    while M.s<q:
        M.step();s=P.snap(M)
        assert s[2]==first[2] and s[3][4]==first[3][4] and s[4][4]==first[4][4]
        if idx+1<len(ks) and M.s==ids[('init',idx+1,0)]:
            idx+=1
            assert M.head==[0,0,0,0,0] and all(not any(M.tapes[t].values()) for t in (0,1,3))
        if rows is not None:rows.append(s)
        assert M.t<=elapsed(m,ks,len(ks)-1)
    assert M.t==elapsed(m,ks,idx)
    assert M.t<=(m+2)**len(Q.unmark(u))
    yes=M.s==q
    if not full:return None,prefix,yes,idx,M.t
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),w if yes else None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,prefix,yes,idx,M.t
