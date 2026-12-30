"""Direct memoized shared-DAG receipt compiler on actual historical G2020
DAGs from physical D2010 source. No original DAG expansion into trees.
Lean role proves standard acceptance/compact size via tree reconstruction;
this finite direct implementation corroborates the lazy DAG traversal."""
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
def memoDAG(P,goals,cap):
    rows=[];ops=[];lookup={};calls=0;expanded=set();hits=0
    bs=list(map(mask,P.base+P.defs));masks=list(map(mask,P.lines))
    def add(m,op,row):
        nonlocal hits
        if m in lookup:hits+=1;return lookup[m]
        i=len(rows);lookup[m]=i;rows.append(row);ops.append(op);return i
    def emit(j):
        nonlocal calls,hits
        calls+=1
        m=masks[j]
        if m in lookup:hits+=1;return lookup[m]
        assert j not in expanded
        expanded.add(j)
        k,*v=P.data[j]
        if k in ('input','def'):
            q=v[0]+(len(P.base) if k=='def' else 0)
            assert bs[q]==m and m<1<<cap
            return add(m,('premise',q),[m,0,q,0,0])
        elif k=='res':
            assert v[0]<j and v[1]<j
            a=emit(v[0]);b=emit(v[1]);p=idx(v[2])
            ca,cb=rows[a][0],rows[b][0]
            assert ca>>p&1 and cb>>(p^1)&1 and resolve(ca,cb,p)==m and m<1<<cap
            return add(m,('res',a,b,p),[m,1,a,b,p])
        else:
            assert k=='weak' and v[0]<j
            a=emit(v[0]);assert not rows[a][0]&~m and m<1<<cap
            return add(m,('weak',a,m),[m,2,a,0,0])
    refs=[emit(j) for j in goals]
    assert len(rows)==len(ops)==len(lookup)<=len(set(masks))<=len(masks)
    assert len(expanded)<=len(P.lines) and calls<=2*len(P.lines)+len(goals)
    assert [rows[i][0] for i in refs]==[masks[j] for j in goals]
    # independent replay of generated earlier references and result masks
    for i,r in enumerate(rows):
        m,t,x,y,p=r
        if t==0:assert m==bs[x]
        elif t==1:assert x<i and y<i and rows[x][0]>>p&1 and rows[y][0]>>(p^1)&1 and m==resolve(rows[x][0],rows[y][0],p)
        else:assert t==2 and x<i and not rows[x][0]&~m
    return len(rows),len(set(masks)),calls,hits,len(expanded)
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2108)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(37):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,4))))
steps=original=distinct=compact=calls=hits=expanded=goalN=0
maxsaved=0
for C in cases:
    n=S.width(C);L=sum(map(len,C));F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    assert S.rawparse(K)==S.spec(C)[0]
    for fn,rev in [(forward,False),(backward,True)]:
        R,goals=fn(C);assert actual_receipt(F,K,R,goals,rev)
        z,d,c,h,e=memoDAG(R,goals,2*(n+2*L))
        original+=len(R.lines);distinct+=d;compact+=z;calls+=c;hits+=h;expanded+=e;goalN+=len(goals)
        maxsaved=max(maxsaved,len(R.lines)-z)
print('physical source cases',len(cases),'steps',steps,'bidirectional receipts',2*len(cases),
      'original rows',original,'distinct original masks',distinct,'compact generated rows',compact,
      'rows saved',original-compact,'max single saving',maxsaved,'goal refs',goalN,
      'DAG visits',calls,'cache hits',hits,'unique expanded source rows',expanded)
