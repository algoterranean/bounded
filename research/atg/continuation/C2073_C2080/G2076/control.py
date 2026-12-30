"""Replay exact actual G2020 goal derivations as proof trees/forests.
The Lean universal producer supports any explicit trees; this finite replay
checks correct original DAG-to-tree expansion and actual goal row matching.
Tree expansion can duplicate shared rows; no polynomial DAG bound claimed."""
import sys,random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt
def idx(p):return 2*(abs(p)-1)+int(p>0)
def mask(c):
    r=0
    for p in c:r|=1<<idx(p)
    return r
def resolve(a,b,p):return (a&~(1<<p))|(b&~(1<<(p^1)))
def emit(P,j,rows,ops,bs,cap):
    k,*v=P.data[j]
    if k in ('input','def'):
        ref=v[0]+(len(P.base) if k=='def' else 0)
        m=bs[ref];op=('premise',ref);r=[m,0,ref,0,0]
    elif k=='res':
        a,b=emit(P,v[0],rows,ops,bs,cap),emit(P,v[1],rows,ops,bs,cap)
        p=idx(v[2]);ca,cb=rows[a][0],rows[b][0]
        assert (ca>>p)&1 and (cb>>(p^1))&1
        m=resolve(ca,cb,p);op=('res',a,b,p);r=[m,1,a,b,p]
    else:
        assert k=='weak'
        a=emit(P,v[0],rows,ops,bs,cap);m=mask(P.lines[j]);assert rows[a][0]&~m==0
        op=('weak',a,m);r=[m,2,a,0,0]
    assert m==mask(P.lines[j]) and m<1<<cap
    i=len(rows);rows.append(r);ops.append(op);return i
def pack(w,xs):
    r=0
    for x in reversed(xs):r=x+(r<<w)
    return r
P,q,R=S.compile_source(('start',),S.sparse_step)
cases=[(),((),),(((0,1),),),(((1,0),(1,1),(1,0)),),(((2,1),),((0,0),(2,1))),(((0,1),(0,1)),((0,0),))]
rng=random.Random(2076)
for _ in range(17):
    n=rng.randrange(1,4);cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,3))))
rowsN=dagN=stepN=goalN=0
for C in cases:
    F=N.encode_formula(C);K,t=S.native(P,F);stepN+=t
    n=S.width(C);L=sum(map(len,C));cap=2*(n+2*L)
    for fn,rev in [(forward,False),(backward,True)]:
        R,goals=fn(C);assert actual_receipt(F,K,R,goals,rev)
        bs=list(map(mask,R.base+R.defs));rs=[];ops=[]
        refs=[emit(R,j,rs,ops,bs,cap) for j in goals]
        assert [rs[i][0] for i in refs]==[mask(R.lines[j]) for j in goals]
        gs=[x for j in refs for x in (j,rs[j][0])]
        fields=[x for rr in rs for x in rr]
        w=max([1]+[x.bit_length() for x in bs+fields+gs])
        for seq in (bs,fields,gs):
            p=pack(w,seq)
            assert [(p>>(w*i))&((1<<w)-1) for i in range(len(seq))]==seq
        rowsN+=len(rs);dagN+=len(R.lines);goalN+=len(goals)
print('actual physical D2010 cases',len(cases),'steps',stepN,'bidirectional forests',len(cases)*2,'original DAG rows',dagN,'emitted tree rows',rowsN,'actual matched goals',goalN)
