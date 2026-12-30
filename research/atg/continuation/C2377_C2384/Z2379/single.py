"""Single-head finite-alphabet five-track compiler for actual PaperI native source.
Concrete local transition instructions, supplied-history map, no future search.
The fixed huge target alphabet/table is indexed rather than serialized in tests.
"""
from pathlib import Path
import sys
from itertools import product
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,compile_portfolio
Z=(0,)*5
ALL=31
Y='Y';NO='N'
def cell(data=Z,H=0,R=0,L=False,S=False):return (tuple(data),H,R,L,S)
BL=cell(); SENT=cell(S=True)
def S(k):return 2+2*k*k+6*k
def flags(bits):
    return sum(1<<i for i,b in enumerate(bits) if b)
def masks(row):
    moves=row.actions[6:]
    return tuple(flags(m==j for m in moves) for j in range(3))
class Compiled:
    def __init__(self,ep):self.q,self.source=ep
    def local(self,s,a,c):
        """Actual one-work-head transition for one scanned cell/input symbol.
        Return new finite control, written alphabet symbol, input move, head move.
        Move convention 0=left,1=stay,2=right.
        """
        tag=s[0];data,H,R,L,end=c
        if tag=='init':return ('sent',),cell(H=ALL,L=True),1,2
        if tag=='sent':return ('read',0,Z),SENT,1,0
        if tag=='read':
            _,p,w=s
            if end:
                r=N.scan_index(p,a,w)
                return ('back',r,0),c,1,0
            w=tuple(data[i] if H>>i&1 else w[i] for i in range(5))
            return ('read',p,w),c,1,2
        _,r,*carry=s
        row=self.source[r];l,stay,right=masks(row)
        if tag=='back':
            left=H&l;new=carry[0]|(H&stay)|(left if L else 0)
            dd=tuple(row.actions[i] if H>>i&1 else data[i] for i in range(5))
            return (('forward',r,0) if L else ('back',r,left)),cell(dd,new,H&right,L),1,(1 if L else 0)
        if tag=='forward':
            if end:return ('extend',r),cell(H=carry[0]),1,2
            return ('forward',r,R),cell(data,H|carry[0],0,L),1,2
        if tag=='extend':return ('rewind',r),SENT,1,0
        if tag=='rewind':
            if not L:return s,c,1,0
            p=row.dest
            dest=(Y,) if p==self.q else (NO,) if p==self.q+1 else ('read',p,Z)
            return dest,c,row.actions[5],1
        raise AssertionError(s)
def snap(t,s,h,x,tape):return t,s,h,x,tuple(sorted((j,c) for j,c in tape.items() if c!=BL))
def physical(comp,F,limit):
    t=0;s=('init',);h=x=0;tape={};out=[snap(t,s,h,x,tape)]
    while s[0] not in (Y,NO):
        s,c,im,xm=comp.local(s,N.read_input(F,h),tape.get(x,BL))
        tape[x]=c;h=min(len(F)+1,max(0,h+im-1));x=max(0,x+xm-1);t+=1
        assert t<=limit
        out.append(snap(t,s,h,x,tape))
    return out
def srcrows(ep,F):
    q,rs=ep
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    out=[P.snap(M)]
    while M.s<q:M.step();out.append(P.snap(M))
    return out
def layout(row,k):
    _,_,_,heads,tapes=row
    ds=[dict(t) for t in tapes]
    return {x:cell(tuple(t.get(x,0) for t in ds),flags(h==x for h in heads),L=x==0)
            for x in range(k+1)}|{k+1:SENT}
def translate(ep,F,rows):
    q,rs=ep
    out=[snap(0,('init',),0,0,{}),snap(1,('sent',),0,1,{0:cell(H=ALL,L=True)})]
    for k,(pre,nxt) in enumerate(zip(rows,rows[1:])):
        _,p,h,heads,tapes=pre
        old=layout(pre,k)
        vals=tuple(dict(tapes[i]).get(heads[i],0) for i in range(5))
        r=N.scan_index(p,N.read_input(F,h),vals);row=rs[r]
        assert P.step(pre,row,F)==nxt
        l,stay,right=masks(row)
        def oldH(x):return old[x][1] if 0<=x<=k else 0
        def written(x):
            data,H,R,L,end=old[x]
            dd=tuple(row.actions[i] if H>>i&1 else data[i] for i in range(5))
            hh=(H&stay)|(H&l if x==0 else 0)|(oldH(x+1)&l)
            return cell(dd,hh,H&right,L)
        def forward(x):
            d,H,R,L,end=written(x)
            return cell(d,H|(oldH(x-1)&right),0,L)
        def add(s,x,T):
            out.append(snap(len(out),s,h,x,T))
        assert len(out)==S(k)
        # Before local read of x, only head flags strictly to its left collected.
        for x in range(k+2):
            w=tuple(vals[i] if heads[i]<x else 0 for i in range(5))
            add(('read',p,w),x,old)
        for x in reversed(range(k+1)):
            T={j:(written(j) if j>x else old[j]) for j in range(k+1)}|{k+1:SENT}
            add(('back',r,oldH(x+1)&l),x,T)
        for x in range(k+2):
            T={j:(forward(j) if j<x else written(j)) for j in range(k+1)}|{k+1:SENT}
            add(('forward',r,oldH(x-1)&right),x,T)
        T={j:forward(j) for j in range(k+1)}|{k+1:cell(H=oldH(k)&right)}
        add(('extend',r),k+2,T)
        new=layout(nxt,k+1)
        assert new==T|{k+2:SENT}
        for x in reversed(range(k+2)):
            add(('rewind',r),x,new)
        assert len(out)==S(k+1)
    last=rows[-1]
    out.append(snap(len(out),(Y if last[1]==q else NO,),last[2],0,layout(last,len(rows)-1)))
    return out
def reverse(ep,trace,T):
    q,_=ep;rows=[]
    assert len(trace)==S(T)+1
    for k in range(T+1):
        t,s,h,x,stored=trace[S(k)]
        assert x==0 and t==S(k)
        p=s[1] if k<T else q if s==(Y,) else q+1
        assert s==(('read',p,Z) if k<T else (Y,) if p==q else (NO,))
        dd=dict(stored);ds=[[] for _ in range(5)];heads=[None]*5
        for j in range(k+1):
            data,H,R,L,end=dd.get(j,BL)
            assert not R and L==(j==0) and not end
            for i,b in enumerate(data):
                if b:ds[i].append((j,b))
                if H>>i&1:assert heads[i] is None;heads[i]=j
        assert all(hd is not None for hd in heads) and dd[k+1]==SENT
        rows.append((k,p,h,tuple(heads),tuple(tuple(x) for x in ds)))
    return rows
def clock(b,T,d):
    v=1;out=[1]
    for _ in range(d):v=min(T,b*v);out.append(v)
    assert v==T
    return out
def mapclock(b,T,C):
    d=len(C)-1;r=C.index(T);U=S(T);out=[]
    def power(i):
        assert i<=r
        return C[i] if i<r else 1 if r==0 else b*C[r-1]
    for j in range(2*d+5):
        if j<=2*r: v=power(j//2)*power((j+1)//2)
        elif j<=2*r+4:v=power(r)**2*b**(j-2*r)
        else:v=U
        out.append(min(U,v))
    assert out[-1]==U
    return out
# Actual dense rectangular alternative supplied history codec. The declared
# work-space width W is explicit and all head positions remain inside it.
# 22 bits per alphabet symbol, padded to 3 bytes; one-hot number fields and fixed finite local-tag widths.
MODES=('init','sent','read','back','forward','extend','rewind',Y,NO)
def cellcode(c):
    d,H,R,L,S0=c
    return sum(b<<(2*i) for i,b in enumerate(d))+(H<<10)+(R<<15)+(int(L)<<20)+(int(S0)<<21)
def uncell(v):
    assert v<1<<22
    d=tuple((v>>(2*i))&3 for i in range(5))
    assert all(b<3 for b in d)
    return cell(d,(v>>10)&31,(v>>15)&31,bool((v>>20)&1),bool((v>>21)&1))
def statecode(s):
    tag=s[0];a=s[1] if len(s)>1 else 0
    b=(sum(v<<(2*i) for i,v in enumerate(s[2])) if tag=='read' else s[2] if len(s)>2 else 0)
    return MODES.index(tag),a,b
def unstate(mode,a,b,q):
    tag=MODES[mode]
    if tag in ('init','sent',Y,NO):assert a==b==0;return (tag,)
    if tag=='read':
        assert a<q and b<1024;w=tuple((b>>(2*i))&3 for i in range(5));assert max(w)<3
        return tag,a,w
    assert a<972*q
    if tag in ('back','forward'):assert b<32;return tag,a,b
    assert b==0;return tag,a
def header_size(q,m,W):return 1+(q+2)+2+2+(m+2)+W
def onehot(n,i):
    assert 0<=i<n
    return bytes(i==j for j in range(n))
def gethot(w):
    assert set(w)<= {0,1} and w.count(1)==1
    return w.index(1)
def pack_dense(comp,F,trace,W):
    U=len(trace)-1;q=comp.q
    out=bytearray()
    for i,(t,s,h,x,stored) in enumerate(trace):
        assert t==i and x<W
        mode,a,b=statecode(s);tag=MODES[mode]
        p,local=(divmod(a,972) if tag in ('back','forward','extend','rewind') else (a,0))
        out.append(mode);out.extend(onehot(q+2,p));out.extend(local.to_bytes(2,'little'))
        out.extend(b.to_bytes(2,'little'))
        out.extend(onehot(len(F)+2,h));out.extend(onehot(W,x))
        T=dict(stored);assert all(j<W for j in T)
        for j in range(W):out.extend(cellcode(T.get(j,BL)).to_bytes(3,'little'))
    return out
def check_dense(comp,F,U,W,packed,yes):
    if U<1 or W<1:return False
    q=comp.q
    R=header_size(q,len(F),W)+3*W
    if len(packed)!=(U+1)*R:return False
    prev=None
    try:
        for t in range(U+1):
            p=t*R;mode=packed[p];p+=1
            def take(k):
                nonlocal p
                v=packed[p:p+k];p+=k;return v
            def read(k):return int.from_bytes(take(k),'little')
            src=gethot(take(q+2));local=read(2);aux=read(2);tag=MODES[mode]
            if tag in ('back','forward','extend','rewind'):
                assert local<972 and src<q;a=972*src+local
            else:assert local==0;a=src
            s=unstate(mode,a,aux,q);h=gethot(take(len(F)+2));x=gethot(take(W))
            T=tuple(uncell(read(3)) for _ in range(W))
            if t==0:assert (s,h,x,T)==(('init',),0,0,(BL,)*W)
            else:
                ps,ph,px,PT=prev
                assert ps[0] not in (Y,NO)
                ds,c,im,xm=comp.local(ps,N.read_input(F,ph),PT[px])
                assert (s,h,x)==(ds,min(len(F)+1,max(0,ph+im-1)),max(0,px+xm-1))
                assert T==PT[:px]+(c,)+PT[px+1:]
            if t<U:assert s[0] not in (Y,NO)
            else:assert s==(Y if yes else NO,)
            prev=s,h,x,T
        return True
    except (AssertionError,IndexError,ValueError):return False
