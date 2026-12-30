"""Fixed-width little-endian actual G2116 direct compiler, no cap expansion.
Charge explicit bit reads/writes and sequential field scans. Native source
fixtures plus accepted synthetic large binary cap/filler fields."""
import sys, random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt
def idx(p):return 2*(abs(p)-1)+int(p>0)
def mask(c):
    r=0
    for p in c:r|=1<<idx(p)
    return r
def bits(n,w):
    assert n.bit_length()<=w
    return tuple((n>>i)&1 for i in range(w))
def unpack(b):
    return sum(v<<i for i,v in enumerate(b))
def packed_fields(xs,w):
    return tuple(v for x in xs for v in bits(x,w))
def direct(bs,raw,goals,cap):
    # width carrier is actual paid max field bit count; goals already give
    # source refs and required masks, no compact cap expansion.
    N0=len(raw);G=len(goals);Bc=len(bs)
    s=max(1,max((x.bit_length() for x in bs+[x for r in raw for x in r]+goals),default=0))
    W=s+N0+Bc+3
    old=packed_fields([x for r in raw for x in r],s)
    basebits=packed_fields(bs,s)
    oldgoals=packed_fields(goals,s)
    new=[];refs=[];calls=expanded=cmp=cost=0
    def field(tape,j,width):
        # a conceptual home-to-home scan of addressed field; actual tuple
        # indexing is just implementation of that scan, charged its length.
        nonlocal cost
        assert (j+1)*width<=len(tape)
        cost+=2*(j+1)*width
        return tuple(tape[j*width+i] for i in range(width))
    def decode(v,limit):
        # bounded accumulator: abort BEFORE copying an unbounded numeric
        # index. Charge unary doubling conservatively.
        nonlocal cost
        a=0
        for b in reversed(v):
            cost+=2*limit+3
            a=2*a+b
            assert a<=limit
        return a
    def extend(v):
        nonlocal cost
        cost+=W
        return v+(0,)*(W-len(v))
    def encode(x):
        nonlocal cost
        cost+=W*(2*(N0+Bc+s+3)+3)
        return bits(x,W)
    def eq(a,b):
        nonlocal cost
        assert len(a)==len(b)
        cost+=3*len(a)
        return all(x==y for x,y in zip(a,b))
    def find(m):
        nonlocal cmp
        for j in range(len(new)//(5*W)):
            cmp+=1
            if eq(field(new,5*j,W),m):return j
        return None
    def add(m,t,x,y,p):
        nonlocal cost
        q=find(m)
        if q is not None:return q
        q=len(new)//(5*W)
        vals=m+encode(t)+encode(x)+encode(y)+encode(p)
        cost+=5*W
        new.extend(vals)
        return q
    def visit(fuel,j):
        nonlocal calls,expanded,cost
        calls+=1
        assert fuel and j<N0
        m=extend(field(old,5*j,s))
        hit=find(m)
        if hit is not None:return hit
        t=decode(field(old,5*j+1,s),2)
        if t==0:
            x=decode(field(old,5*j+2,s),Bc-1)
            assert eq(m,extend(field(basebits,x,s)))
            hit=add(m,0,x,0,0)
        elif t==1:
            x=decode(field(old,5*j+2,s),j-1)
            y=decode(field(old,5*j+3,s),j-1)
            p=decode(field(old,5*j+4,s),s-1)
            a=visit(fuel-1,x);b=visit(fuel-1,y)
            ca=field(new,5*a,W);cb=field(new,5*b,W)
            assert ca[p] and cb[p^1]
            rv=tuple((ca[i] and i!=p) or (cb[i] and i!=p^1) for i in range(W))
            cost+=8*W
            assert eq(rv,m)
            hit=add(m,1,a,b,p)
        else:
            x=decode(field(old,5*j+2,s),j-1)
            a=visit(fuel-1,x)
            ca=field(new,5*a,W)
            cost+=4*W
            assert all(not x or y for x,y in zip(ca,m))
            hit=add(m,2,a,0,0)
        expanded+=1
        return hit
    for i in range(G):
        j=decode(field(oldgoals,i,s),N0-1)
        refs.append(visit(N0,j))
    R=len(new)//(5*W)
    # Independent numeric transport check exactly old cap -- no 2^cap.
    nums=[unpack(new[i:i+W]) for i in range(0,len(new),W)]
    rows=[nums[i:i+5] for i in range(0,len(nums),5)]
    assert [rows[i][0] for i in refs]==[raw[i][0] for i in goals]
    assert len(set(r[0] for r in rows))==R<=N0 and calls<=2*N0+G
    for i,(m,t,x,y,p) in enumerate(rows):
        assert m.bit_length()<=cap
        if t==0:assert m==bs[x]
        elif t==1:assert x<i and y<i and rows[x][0]>>p&1 and rows[y][0]>>(p^1)&1 and m==((rows[x][0]&~(1<<p))|(rows[y][0]&~(1<<(p^1))))
        else:assert t==2 and x<i and not rows[x][0]&~m
    assert cmp<=(3*N0+G)*N0 and expanded<=N0
    base_out=packed_fields(bs,W);goal_out=packed_fields([x for j in refs for x in (j,rows[j][0])],W)
    assert len(base_out)==W*Bc and len(new)==5*W*R and len(goal_out)==2*W*G
    # Sequential scan charge bound: padded source+output and one
    # unary-accumulator decode per relevant field. A coarse global bound.
    H=W+G+1
    assert cost<=13*H**2*cmp+100*H**2*(calls+expanded+G)<=600*H**4
    return R,calls,expanded,cmp,cost,W
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2124)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(28):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,4))))
stats=[0]*7
for C in cases:
    n=S.width(C);L=sum(map(len,C));F=N.encode_formula(C);K,t=S.native(P,F);stats[0]+=t
    assert S.rawparse(K)==S.spec(C)[0]
    for fn,rev in [(forward,False),(backward,True)]:
        R,goals=fn(C);assert actual_receipt(F,K,R,goals,rev)
        bs=list(map(mask,R.base+R.defs));raw=[]
        for c,r in zip(R.lines,R.data):
            m=mask(c);k,*v=r
            if k in ('input','def'):raw.append([m,0,v[0]+(len(R.base) if k=='def' else 0),0,0])
            elif k=='res':raw.append([m,1,v[0],v[1],idx(v[2])])
            else:raw.append([m,2,v[0],0,0])
        stats[1]+=len(raw)
        a,b,c,d,e,w=direct(bs,raw,goals,2*(n+2*L))
        for i,v in enumerate((a,b,c,d,e),2):stats[i]+=v
print('physical cases',len(cases),'bidirectional receipts',2*len(cases),'steps,old rows,new rows,calls,expanded,comparisons,charged bit scans',stats)
for n in (16,64,128):
    # giant numeric cap and ignored base/weak fields remain bounded by
    # their actual physical bit width and never enter shift or delay.
    giant=1<<120
    raw=[[3,0,0,giant,giant]]+[[3,1,i-1,i-1,0] for i in range(1,n)]
    a,b,c,d,e,w=direct([3],raw,[n-1],1<<500)
    assert (a,b,c)==(1,2*n-1,n)
    print('huge binary cap, shared rows',n,'new',a,'calls',b,'expanded',c,'cmp',d,'bit scans',e,'paid width',w)
