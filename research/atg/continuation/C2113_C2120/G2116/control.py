"""Direct fuel-bounded lazy DAG visit matching G2116 structural algorithm.
Each actual accepted old row and goal is from a physical D2010/G2020
receipt. Includes self-pivot tautological DAG with exponential tree size."""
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
def direct(bs,raw,goals,cap):
    rows=[];ops=[];expanded=[];calls=0;cmp=0;hits=0
    def find(m):
        nonlocal cmp
        for i,r in enumerate(rows):
            cmp+=1
            if r[0]==m:return i
        return None
    def add(m,op,row):
        nonlocal hits
        i=find(m)
        if i is not None:hits+=1;return i
        i=len(rows);rows.append(row);ops.append(op);return i
    def visit(fuel,j):
        nonlocal calls,hits
        calls+=1
        assert fuel>0 and j<len(raw)
        m,t,x,y,p=raw[j]
        q=find(m)
        if q is not None:hits+=1;return q
        assert j not in expanded
        if t==0:
            assert bs[x]==m and m<1<<cap
            q=add(m,('premise',x),[m,0,x,0,0])
        elif t==1:
            assert x<j and y<j
            a=visit(fuel-1,x);b=visit(fuel-1,y)
            ca,cb=rows[a][0],rows[b][0]
            assert ca>>p&1 and cb>>(p^1)&1 and resolve(ca,cb,p)==m and m<1<<cap
            q=add(m,('res',a,b,p),[m,1,a,b,p])
        else:
            assert t==2 and x<j
            a=visit(fuel-1,x)
            assert not rows[a][0]&~m and m<1<<cap
            q=add(m,('weak',a,m),[m,2,a,0,0])
        expanded.append(j)
        return q
    refs=[visit(len(raw),j) for j in goals]
    assert [rows[i][0] for i in refs]==[raw[i][0] for i in goals]
    assert len(expanded)==len(set(expanded))<=len(raw)
    assert calls<=2*len(expanded)+len(goals)<=2*len(raw)+len(goals)
    assert len(ops)==len(rows)==len(set(r[0] for r in rows))<=len(expanded)
    assert cmp<=(calls+len(expanded))*len(rows)<=(3*len(raw)+len(goals))*len(raw)
    for i,(m,t,x,y,p) in enumerate(rows):
        if t==0:assert m==bs[x]
        elif t==1:assert x<i and y<i and rows[x][0]>>p&1 and rows[y][0]>>(p^1)&1 and m==resolve(rows[x][0],rows[y][0],p)
        else:assert t==2 and x<i and not rows[x][0]&~m
    return len(rows),calls,len(expanded),cmp,hits
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2116)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(37):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,4))))
steps=orig=out=calls=expanded=cmp=hits=goalsN=0
for C in cases:
    n=S.width(C);L=sum(map(len,C));F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    assert S.rawparse(K)==S.spec(C)[0]
    for fn,rev in [(forward,False),(backward,True)]:
        R,goals=fn(C);assert actual_receipt(F,K,R,goals,rev)
        bs=list(map(mask,R.base+R.defs));raw=[]
        for c,r in zip(R.lines,R.data):
            m=mask(c);k,*v=r
            if k in ('input','def'):raw.append([m,0,v[0]+(len(R.base) if k=='def' else 0),0,0])
            elif k=='res':raw.append([m,1,v[0],v[1],idx(v[2])])
            else:raw.append([m,2,v[0],0,0])
        a,b,c,d,e=direct(bs,raw,goals,2*(n+2*L))
        orig+=len(raw);out+=a;calls+=b;expanded+=c;cmp+=d;hits+=e;goalsN+=len(goals)
print('physical cases',len(cases),'source steps',steps,'bidirectional receipts',2*len(cases),
 'old rows',orig,'direct compact rows',out,'exact goals',goalsN,'calls',calls,'expanded',expanded,'lookup comparisons',cmp,'hits',hits)
# Genuine valid diamond DAG: resolving the same tautological clause with
# itself on a signed pivot leaves the clause unchanged. Its fully unfolded
# binary tree has 2**N-1 nodes; direct demand expands each original index
# at most once and stores a single exact mask.
for n in (16,64,256):
    raw=[[3,0,0,0,0]]+[[3,1,i-1,i-1,0] for i in range(1,n)]
    a,b,c,d,e=direct([3],raw,[n-1],2)
    assert (a,b,c)==(1,2*n-1,n)
    print('shared tautology DAG',n,'old rows',a,'generated rows',b,'calls',c,'expansions',d,'comparisons')
