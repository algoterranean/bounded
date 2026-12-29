"""Literal random slot catalog specialized to a concrete clocked FP generator family.
Native historical transition table compares exact raw keys, then scans Val.
No arbitrary future proof history used, no ambient UNSAT oracle.
"""
from pathlib import Path
import sys
from itertools import product
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,initial,describe_step
YES='Y';NO='N'
def neg():return (0,)
def pos(j):return (1,)+(1,)*j+(0,)
def decode(s):
    if not s:return None
    if s[0]==0:return ('N',None)
    try:return ('Y',s.index(0,1)-1)
    except ValueError:return None
def slot(prefix,L,tail):
    assert len(prefix)<=L and len(tail)==L-len(prefix)
    return tuple(prefix)+tuple(tail)
def compile_catalog(X,a,L,g,h):
    assert len(a)%L==0
    entries=[];witnesses=[]
    for i in range(len(a)//L):
        key=tuple(g[i](X));dec=decode(tuple(a[i*L:(i+1)*L]))
        if dec is None:entries.append((key,'skip',None));continue
        sign,j=dec
        if sign=='N':entries.append((key,'N',None));continue
        if j>=len(h):entries.append((key,'skip',None));continue
        w=tuple(h[j](X));idx=len(witnesses);witnesses.append(w)
        entries.append((key,'Y',idx))
    A=tuple(witnesses)
    start=('start',)
    def entry(i):
        return ('rew',i) if i<len(entries) else NO
    def next_step(s,a):
        mode=s[0]
        if mode=='start':return entry(0),1
        if mode=='rew':
            i=s[1]
            if a==0:return ('match',i,0),2
            return s,0
        if mode=='match':
            _,i,k=s;key,sign,j=entries[i]
            if sign=='skip':return entry(i+1),1
            if k<len(key):
                if a==key[k]+1:return ('match',i,k+1),2
                return entry(i+1),1
            if a!=3:return entry(i+1),1
            if sign=='N':return NO,1
            return ('valrew',i,j),0
        if mode=='valrew':
            _,i,j=s
            if a==0:return ('val',i,initial(j)),2
            return s,0
        _,i,v=s
        # Force the prior Val scanner to only test its designated witness.
        _,j,*rest=v
        vv=('s',0,*rest)
        d,m=describe_step((A[j],),vv,a)
        if d==YES:return YES,m
        if d==NO:return entry(i+1),1
        assert d[0]=='s'
        return ('val',i,('s',j,*d[2:])),m
    names=[start];ids={start:0}
    for s in names:
        for a0 in range(4):
            d,_=next_step(s,a0)
            if d not in (YES,NO) and d not in ids:ids[d]=len(names);names.append(d)
    active=len(names);literal=tuple(X)+tuple(a);q=active+len(literal);rows=[]
    for s in names:
        for a0 in range(4):
            d,m=next_step(s,a0)
            rows.extend([N.Row(q if d==YES else q+1 if d==NO else ids[d],(0,)*5+(m,)+(1,)*5)]*243)
    # Unreachable literal block makes the exact source distinguish all X,a,
    # even when two different tails decode to identical operational slots.
    for k,bit in enumerate(literal):
        rows.extend([N.Row(active+k,(bit+1,0,0,0,0)+(1,)+(1,)*5)]*972)
    rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5)
    assert ep==(q,rows)
    u=Q.mark((1,)*(3+(10*len(entries)+5).bit_length()))
    return E,ep,u,entries,A
def run(comp,F,full=True):
    E,ep,u,entries,A=comp;q,rs=ep;raw=tuple(Q.unmark(F))
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)] if full else None
    while M.s<q:
        M.step()
        if full:rows.append(P.snap(M))
        assert M.t<=10*(len(entries)+1)*(len(raw)+2)
    w=None;stop=len(entries)
    for i,(k,s,j) in enumerate(entries):
        if k!=raw:continue
        if s=='N':stop=i;break
        if s=='Y' and Q.val(F,Q.mark(A[j])):w=A[j];stop=i;break
    assert (M.s==q)==(w is not None)
    if not full:return None,w,stop,M.t
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),w))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    if w is not None:assert Q.qcheck(E,u,F,Q.mark(w),z,ep)
    return z,w,stop,M.t
