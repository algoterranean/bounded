"""Independent numeric instruction compiler on actual G2020 receipt scripts.
All generated result masks and actual packed arrays checked. G2068 Lean
proves universal acceptance of this compiler, not just these controls."""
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
def erase(a,p):return a^(a&(1<<p))
def res(a,b,p):return erase(a,p)|erase(b,p^1)
def carrier(n):return 0 if not n else 1<<(n-1)
def pack(w,xs):
    assert all(0<=x<1<<w for x in xs)
    a=0
    for x in reversed(xs):a=x+(a<<w)
    return a
def slot(w,a,i):return (a>>(w*i))&((1<<w)-1)
def compileOne(bs,rows,cap,op):
    k,*v=op
    if k=='input':
        j=v[0]
        if 0<=j<len(bs) and bs[j]<1<<cap:return [bs[j],0,j,0,0]
    if k=='res':
        i,j,p=v
        if 0<=i<len(rows) and 0<=j<len(rows):
            a,b=rows[i][0],rows[j][0]
            c=res(a,b,p)
            if (a>>p)&1 and (b>>(p^1))&1 and c<1<<cap:return [c,1,i,j,p]
    if k=='weak':
        i,c=v
        if 0<=i<len(rows) and c<1<<cap and rows[i][0]&~c==0:return [c,2,i,0,0]
    return None
def compileOps(bs,cap,ops):
    rows=[]
    for op in ops:
        r=compileOne(bs,rows,cap,op)
        if r is None:return None
        rows.append(r)
    return rows
def from_receipt(P):
    ops=[]
    for C,r in zip(P.lines,P.data):
        k,*v=r
        if k=='input':ops.append(('input',v[0]))
        elif k=='def':ops.append(('input',len(P.base)+v[0]))
        elif k=='res':ops.append(('res',v[0],v[1],idx(v[2])))
        elif k=='weak':ops.append(('weak',v[0],mask(C)))
        else:raise AssertionError(k)
    return ops
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2068)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(35):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,4))))
steps=rowsN=gN=fieldsN=0
for C in cases:
    F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    assert S.rawparse(K)==S.spec(C)[0]
    n=S.width(C);L=sum(map(len,C));cap=2*(n+2*L)
    for f,rev in [(forward,False),(backward,True)]:
        R,goals=f(C);assert actual_receipt(F,K,R,goals,rev)
        ops=from_receipt(R);bs=list(map(mask,R.base+R.defs))
        rows=compileOps(bs,cap,ops);assert rows is not None
        assert [r[0] for r in rows]==list(map(mask,R.lines))
        gf=[x for j in goals for x in (j,rows[j][0])]
        fields=[x for r in rows for x in r]
        w=max([1]+[x.bit_length() for x in bs+fields+gf])
        assert carrier(w).bit_length()==w
        basePack,rowPack,goalPack=[pack(w,seq) for seq in (bs,fields,gf)]
        assert basePack>>(w*len(bs))==rowPack>>(w*len(fields))==goalPack>>(w*len(gf))==0
        for p,seq in [(basePack,bs),(rowPack,fields),(goalPack,gf)]:
            assert [slot(w,p,i) for i in range(len(seq))]==seq
        for i,j in enumerate(goals):assert j<len(rows) and slot(w,goalPack,2*i+1)==rows[j][0]
        rowsN+=len(rows);gN+=len(goals);fieldsN+=len(bs)+len(fields)+len(gf)
edge=0
for a in range(8):
    for x in range(5):
        for b in range(8):
            bs=[(1<<(2*a))|(1<<(2*x+1)),(1<<(2*x))|(1<<(2*b+1))]
            rr=compileOps(bs,16,[('input',0),('input',1),('res',0,1,2*x+1)])
            assert rr[-1][0]==((1<<(2*a))|(1<<(2*b+1)))
            edge+=1
bad=[([1],4,[('input',1)]),([1],4,[('input',0),('res',0,1,0)]),
     ([1],4,[('input',0),('res',0,0,0)]),([1],4,[('input',0),('weak',0,0)])]
for bs,c,ops in bad:assert compileOps(bs,c,ops) is None
print('actual D2010 raw fixtures',len(cases),'physical steps',steps,'G2020 bidirectional receipts',2*len(cases),
 'generated rows exact',rowsN,'goals',gN,'packed fields',fieldsN,'edge proofs',edge,'invalid scripts rejected',len(bad))
