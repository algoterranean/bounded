"""Actual variable-arity arena decoder and metadata controls."""
from pathlib import Path
import sys,gzip,itertools
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def nat(w,u):
    b=len(w)-1;j=u
    while j<b and w[j]:j+=1
    if j==b:raise ValueError('header')
    k=j-u;p=j+1;r=p+k
    if r>b or k and not w[r-1]:raise ValueError('payload')
    return sum(w[p+i]<<i for i in range(k)),r

def decode(w,cap):
    count,u=nat(w,0)
    if u+count>len(w)-1:raise ValueError('unpaid count')
    T=[];sz=[0];mv=[0];keys=set();rawkeys=set();cursors=[u]
    for i in range(count):
        op,u=nat(w,u);x=y=0
        if op>=2:x,u=nat(w,u)
        if op>=4:y,u=nat(w,u)
        if op>7:raise ValueError('op')
        raw=(op,x,y)
        if op<=1:l=r=v=0
        elif op==2:
            if x==0:raise ValueError('zero var')
            l=r=0;v=x
        elif op==3:
            if x>=i:raise ValueError('future child')
            l=x+1;r=v=0
        else:
            if x>=i or y>=i:raise ValueError('future children')
            l=x+1;r=y+1;v=0
        key=(op,l,r,v)
        assert (raw in rawkeys)==(key in keys)
        if key in keys:raise ValueError('duplicate')
        keys.add(key);rawkeys.add(raw)
        if op<=1:s=1;m=0
        elif op==2:s=1+v.bit_length();m=v
        elif op==3:s=1+sz[l];m=mv[l]
        else:s=1+sz[l]+sz[r];m=max(mv[l],mv[r])
        if s>cap:raise ValueError('size cap')
        assert l<=i and r<=i and u>cursors[-1]
        T.append(key);sz.append(s);mv.append(m);cursors.append(u)
    return T,sz,mv,cursors

def reference(w,cap):
    D=E.N.Decode(w);count=D.nat()
    if count>D.N-D.i:raise ValueError('unpaid count')
    nodes=[];sz=[];mv=[];seen=set();cs=[D.i]
    for _ in range(count):
        op=D.nat();xs=tuple(D.nat() for _ in range(E.arity[op]))
        row=(op,*xs)
        if row in seen:raise ValueError('dup')
        if op==2:
            if xs[0]==0:raise ValueError('zero var')
            size=1+xs[0].bit_length();maxv=xs[0]
        else:
            if any(j>=len(nodes) for j in xs):raise ValueError('ref')
            size=1+sum(sz[j] for j in xs);maxv=max((mv[j] for j in xs),default=0)
        if size>cap:raise ValueError('cap')
        seen.add(row);nodes.append(row);sz.append(size);mv.append(maxv);cs.append(D.i)
    normal=[(op,(x[0]+1 if op>=3 else 0),(x[1]+1 if op>=4 else 0),(x[0] if op==2 else 0))
            for op,*x in nodes]
    return normal,[0]+sz,[0]+mv,cs

def test(label,proof,cap):
    def run(fun):
        try:return fun(proof,cap)
        except (ValueError,KeyError,IndexError):return None
    x,y=run(decode),run(reference)
    assert x==y
    if x is None:
        print(label,'rejected')
    else:print(label,'nodes',len(x[0]),'end',x[3][-1],'max expanded size',max(x[1]),'maxvar',max(x[2]),'field checks',sum(map(len,x)))
tiny=root/'C2561_C2568/R2561'
raw=(tiny/'tiny.raw.bits').read_bytes();proof=(tiny/'tiny.ef.bits').read_bytes()
test('tiny',proof,(len(raw)+len(proof)+1)**3)
large=root/'C2537_C2544/D2538'
raw=gzip.decompress((large/'m3-full.raw.gz').read_bytes());proof=gzip.decompress((large/'m3-full.ef.gz').read_bytes())
test('stored-affine',proof,(len(raw)+len(proof)+1)**3)

def wire(rows):
    return bytes(E.N.encnat(len(rows))+[b for row in rows for x in row for b in E.N.encnat(x)]+[1])
for name,rows,cap in [('empty',[],1),('duplicate',[(0,),(0,)],100),('future',[(3,0)],100),
                       ('zero-var',[(2,0)],100),('bad-op',[(8,0,0)],100),
                       ('over-cap',[(0,),(3,0)],1),
                       ('valid',[(0,),(1,),(2,3),(3,2),(4,2,3),(7,3,4)],100)]:
    test(name,wire(rows),cap)
