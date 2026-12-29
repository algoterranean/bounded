"""Exact occurrence/cycle address linkage and shared DAG replay on actual
D2010 physical output. Universal standard proofs are in role Lean files."""
import sys,random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt
def idx(l):return 2*(abs(l)-1)+int(l>0)
def mask(C):
    r=0
    for l in C:r|=1<<idx(l)
    return r
def pos(n,i):return 2*(n+i)+1
def cycle(group):
    if not group:return []
    return list(zip(group,group[1:]+group[:1]))
def nextOccurrence(group,i):
    return next((j for j in group if j>i),group[0])
def indexed(C,n):
    ls=[l for c in C for l in c];L=len(ls);seen=0;chains=[];pairs=[]
    for c in C:
        cs=[(2*(n+seen+j)+int(b),2*(n+L+seen+j)+1) for j,(v,b) in enumerate(c)]
        for j,(v,b) in enumerate(c):assert ls[seen+j]==(v,b)
        assert len({p for p,_ in cs})==len(cs)
        assert all(p<2*(n+L)<=q and q%2==1 for p,q in cs)
        if not cs:chains.append([])
        else:
            chains.append([cs[0][0],cs[0][1]])
            for (_,a),(l,b) in zip(cs,cs[1:]):chains.append([a^1,l,b])
            chains.append([cs[-1][1]^1])
        pairs+=cs;seen+=len(c)
    groups={v:[i for i,(u,b) in enumerate(ls) if u==v] for v in range(n)}
    edges=[]
    for i,(v,b) in enumerate(ls):
        g=groups[v];j=nextOccurrence(g,i)
        edges.append([pos(n,i)^1,pos(n,j)])
        assert (i,j) in cycle(g)
        r=g[0];k=g.index(i)
        if k:
            f=g[:k+1];back=g[k:]+[r]
            assert all(e in cycle(g) for e in zip(f,f[1:]))
            assert all(e in cycle(g) for e in zip(back,back[1:]))
    roster={(i,j) for g in groups.values() for i,j in cycle(g)}
    assert roster=={(i,nextOccurrence(groups[v],i)) for i,(v,b) in enumerate(ls)}
    return chains+edges,len(pairs),len(edges)
def compile_shared(bs,ops,cap):
    rows=[]
    for k,*v in ops:
        if k=='premise':
            j=v[0];m=bs[j];r=[m,0,j,0,0]
        elif k=='res':
            i,j,p=v;assert i<len(rows) and j<len(rows)
            a,b=rows[i][0],rows[j][0]
            assert a>>p&1 and b>>(p^1)&1
            m=(a&~(1<<p))|(b&~(1<<(p^1)));r=[m,1,i,j,p]
        else:
            i,m=v;assert i<len(rows) and rows[i][0]&~m==0;r=[m,2,i,0,0]
        assert 0<=m<1<<cap
        rows.append(r)
    return rows
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2084)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(32):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,4))))
steps=occ=edge=nr=ng=0
for C in cases:
    n=S.width(C);L=sum(map(len,C));F=N.encode_formula(C);K,t=S.native(P,F);steps+=t
    D=S.rawparse(K)
    expected,o,e=indexed(C,n)
    actual=[[2*(n+v)+int(b) for v,b in c] for c in D]
    assert expected==actual
    occ+=o;edge+=e
    for fn,rev in [(forward,False),(backward,True)]:
        R,goals=fn(C);assert actual_receipt(F,K,R,goals,rev)
        bs=list(map(mask,R.base+R.defs));ops=[];raw=[]
        for c,r in zip(R.lines,R.data):
            k,*v=r;m=mask(c)
            if k in ('input','def'):
                j=v[0]+(len(R.base) if k=='def' else 0)
                ops.append(('premise',j));raw.append([m,0,j,0,0])
            elif k=='res':
                i,j,p=v;ops.append(('res',i,j,idx(p)));raw.append([m,1,i,j,idx(p)])
            else:
                i=v[0];ops.append(('weak',i,m));raw.append([m,2,i,0,0])
        generated=compile_shared(bs,ops,2*(n+2*L))
        assert generated==raw and len(ops)==len(R.lines)
        assert [generated[i][0] for i in goals]==[mask(R.lines[i]) for i in goals]
        nr+=len(raw);ng+=len(goals)
print('physical D2010 raw cases',len(cases),'steps',steps,'exact ordered occurrence coordinates',occ,'actual cycle edges',edge,'shared directional receipts',2*len(cases),'exact original DAG rows',nr,'goal refs preserved',ng)
