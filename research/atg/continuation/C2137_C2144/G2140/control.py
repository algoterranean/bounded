"""Use literal dynamic two-tape pulses for EVERY find in actual G2132
bit-DAG traversal. Physical cache rows are s mask cells + four W fields."""
import sys,random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt
def idx(p):return 2*(abs(p)-1)+int(p>0)
def mask(c):
    z=0
    for p in c:z|=1<<idx(p)
    return z
def word(v,s):return tuple((v>>j)&1 for j in range(s))
def num(w):return sum(b<<j for j,b in enumerate(w))
def pack(xs,s):return sum(x<<(s*j) for j,x in enumerate(xs))
def fields(s,count,data):return [data[j*s:(j+1)*s] for j in range(count)]
def lookup(s,W,m,rows):
    cache=tuple(b for r in rows for chunk in (r[0],word(r[1],W),word(r[2],W),word(r[3],W),word(r[4],W)) for b in chunk)
    assert len(cache)==(s+4*W)*len(rows)
    assert len(m)==s
    src=tar=0;good=True;probes=ticks=0
    def step(p):
        nonlocal src,tar,good,probes,ticks
        ticks+=1
        if p=='dispatch':good=True;probes+=1
        elif p=='cmp':
            assert src<len(cache) and tar<len(m)
            good=(cache[src]==m[tar]) and good
            src+=1;tar+=1
        elif p=='srcR':assert src<len(cache);src+=1
        elif p=='targetL':assert tar>0;tar-=1
    for j in range(len(rows)):
        assert (src,tar)==(j*(s+4*W),0)
        step('dispatch')
        for _ in range(s):step('cmp')
        if good:break
        for _ in range(s):step('targetL')
        for _ in range(4*W):step('srcR')
    answer=probes-1 if probes and good else None
    expected=next((j for j,r in enumerate(rows) if r[0]==m),None)
    assert answer==expected
    charge=(s+1)*probes
    assert ticks<=(2*s+4*W+1)*len(rows)
    assert ticks<=(2*s+4*W+1)*charge
    assert ticks==((2*s+4*W+1)*probes if answer is None else (2*s+4*W+1)*(probes-1)+(s+1))
    if answer is None:assert (src,tar)==(len(cache),0)
    else:assert (src,tar)==(answer*(s+4*W)+s,s)
    # Home return on independent heads, not part of exact forward pulse count.
    restore=src+tar
    assert restore<=ticks*2
    return answer,probes,charge,ticks,restore
def direct(bs,raw,js,cap):
    fs=[v for r in raw for v in r];n=len(raw);g=len(js)
    s=max(1,max((v.bit_length() for v in fs+bs+js),default=0));W=s+n+len(bs)+3
    wire=word(pack(fs,s),s*len(fs));f=fields(s,5*n,wire)
    br=[(f[j],*[num(x) for x in f[j+1:j+5]]) for j in range(0,len(f),5)]
    rows=[];calls=expanded=probes=charge=ticks=restore=lookups=0
    def find(m):
        nonlocal probes,charge,ticks,restore,lookups
        j,p,c,t,r=lookup(s,W,m,rows)
        probes+=p;charge+=c;ticks+=t;restore+=r;lookups+=1
        return j
    def add(row):
        q=find(row[0])
        if q is not None:return q
        q=len(rows);rows.append(row);return q
    def visit(fuel,j):
        nonlocal calls,expanded
        assert fuel>0 and j<n;calls+=1
        m,t,x,y,p=br[j];q=find(m)
        if q is not None:return q
        if t==0:q=add((m,0,x,0,0))
        elif t==1:
            a=visit(fuel-1,x);b=visit(fuel-1,y);q=add((m,1,a,b,p))
        else:
            assert t==2
            a=visit(fuel-1,x);q=add((m,2,a,0,0))
        expanded+=1;return q
    refs=[visit(n,j) for j in js]
    rs=[(num(m),t,x,y,p) for m,t,x,y,p in rows]
    assert [rs[j][0] for j in refs]==[raw[j][0] for j in js]
    assert calls<=2*n+g and expanded<=n and len(rs)<=n and lookups==calls+expanded
    assert charge==(s+1)*probes and charge<=(3*n+g)*(s+1)*n
    assert ticks<=(2*s+4*W+1)*charge and restore<=2*ticks
    for j,(m,t,x,y,p) in enumerate(rs):
        assert m.bit_length()<=cap
        if t==0:assert m==bs[x]
        elif t==1:
            assert x<j and y<j and rs[x][0]>>p&1 and rs[y][0]>>(p^1)&1
            assert m==(rs[x][0]&~(1<<p))|(rs[y][0]&~(1<<(p^1)))
        else:assert t==2 and x<j and not rs[x][0]&~m
    for fs in (bs,[v for r in rs for v in r],[v for j in refs for v in (j,rs[j][0])]):
        assert max((x.bit_length() for x in fs),default=0)<=W
        assert [num(w) for w in fields(W,len(fs),word(pack(fs,W),W*len(fs)))]==fs
    return len(rs),calls,expanded,lookups,probes,charge,ticks,restore
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2140)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(24):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,3))))
stats=[0]*10
for C in cases:
    n=S.width(C);L=sum(map(len,C));F=N.encode_formula(C);K,t=S.native(P,F);stats[0]+=t
    assert S.rawparse(K)==S.spec(C)[0]
    for fn,rev in [(forward,False),(backward,True)]:
        R,js=fn(C);assert actual_receipt(F,K,R,js,rev)
        bs=list(map(mask,R.base+R.defs));raw=[]
        for c,r in zip(R.lines,R.data):
            m=mask(c);k,*v=r
            if k in ('input','def'):raw.append([m,0,v[0]+(len(R.base) if k=='def' else 0),0,0])
            elif k=='res':raw.append([m,1,v[0],v[1],idx(v[2])])
            else:raw.append([m,2,v[0],0,0])
        stats[1]+=len(raw)
        for i,v in enumerate(direct(bs,raw,js,2*(n+2*L)),2):stats[i]+=v
print('physical source cases',len(cases),'receipts',2*len(cases),'source steps,old,new,calls,expanded,lookups,probes,charge,actual pulses,return moves',stats)
for n in (16,64,128):
    giant=1<<160
    raw=[[3,0,0,giant,giant]]+[[3,1,i-1,i-1,0] for i in range(1,n)]
    got=direct([3],raw,[n-1],1<<1000)
    assert got[:3]==(1,2*n-1,n)
    print('shared huge cap',n,'new,calls,expanded,lookups,probes,charge,pulses,return',got)
