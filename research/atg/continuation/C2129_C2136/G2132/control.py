"""Independent literal bit-DAG compiler. Read real packed field bytes,
split padded words, compare complete finite bit strings, append original
mask bits with remapped refs, emit exact re-decoded accepted DAG."""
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
def unpackfields(s,count,data):return [data[j*s:(j+1)*s] for j in range(count)]
def direct(bs,raw,js,cap):
    fields=[v for r in raw for v in r];N0=len(raw);G=len(js)
    s=max(1,max((v.bit_length() for v in fields+bs+js),default=0));W=s+N0+len(bs)+3
    wire=word(pack(fields,s),s*len(fields));f=unpackfields(s,5*N0,wire)
    assert [num(x) for x in f]==fields
    bitsraw=[(f[j],*[num(x) for x in f[j+1:j+5]]) for j in range(0,len(f),5)]
    rows=[];calls=expanded=charge=probes=0
    def eq(a,b):
        nonlocal charge,probes
        assert len(a)==len(b)==s
        h=True
        for x,y in zip(a,b):
            # do not short-circuit the complete bit scan
            e=x==y
            h=e and h
            charge+=1
        charge+=1;probes+=1
        return h
    def find(m):
        for i,r in enumerate(rows):
            if eq(r[0],m):return i
        return None
    def add(row):
        i=find(row[0])
        if i is not None:return i
        i=len(rows);rows.append(row);return i
    def visit(fuel,j):
        nonlocal calls,expanded
        assert fuel>0 and j<N0
        calls+=1
        m,t,x,y,p=bitsraw[j]
        q=find(m)
        if q is not None:return q
        if t==0:q=add((m,0,x,0,0))
        elif t==1:
            a=visit(fuel-1,x);b=visit(fuel-1,y)
            q=add((m,1,a,b,p))
        else:
            assert t==2
            a=visit(fuel-1,x)
            q=add((m,2,a,0,0))
        expanded+=1
        return q
    refs=[visit(N0,j) for j in js]
    rs=[(num(m),t,x,y,p) for m,t,x,y,p in rows]
    assert [rs[j][0] for j in refs]==[raw[j][0] for j in js]
    assert calls<=2*N0+G and expanded<=N0 and len(rs)<=N0
    assert charge==(s+1)*probes and charge<=(calls+expanded)*(s+1)*len(rs)<=(3*N0+G)*(s+1)*N0
    # Independent true original cap and row chronology; cap may have
    # enormous numeric magnitude but validate bit length directly.
    for j,(m,t,x,y,p) in enumerate(rs):
        assert m.bit_length()<=cap
        if t==0:assert m==bs[x]
        elif t==1:
            assert x<j and y<j and rs[x][0]>>p&1 and rs[y][0]>>(p^1)&1
            assert m==(rs[x][0]&~(1<<p))|(rs[y][0]&~(1<<(p^1)))
        else:assert t==2 and x<j and not rs[x][0]&~m
    outfields=[x for r in rs for x in r];outgoals=[x for j in refs for x in (j,rs[j][0])]
    assert max((z.bit_length() for z in outfields+outgoals),default=0)<=W
    for fs in (bs,outfields,outgoals):
        wire=word(pack(fs,W),W*len(fs))
        assert [num(x) for x in unpackfields(W,len(fs),wire)]==fs
    return len(rs),calls,expanded,probes,charge
P,q,R=S.compile_source(('start',),S.sparse_step)
rng=random.Random(2132)
cases=[(),((),),(((0,1),),),(((2,0),(2,1),(2,0)),),(((4,1),(1,0)),((4,0),))]
for _ in range(35):
    n=rng.randrange(1,6)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,4))))
stats=[0]*7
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
print('physical cases',len(cases),'receipts',2*len(cases),'steps,old,new,calls,expanded,row probes,charged bit comparisons+probes',stats)
for n in (16,64,256):
    giant=1<<160
    raw=[[3,0,0,giant,giant]]+[[3,1,i-1,i-1,0] for i in range(1,n)]
    got=direct([3],raw,[n-1],1<<1000)
    assert got[:3]==(1,2*n-1,n)
    print('huge cap shared rows',n,'new,calls,expanded,probes,charge',got)
