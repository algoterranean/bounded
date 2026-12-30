"""Independent extension and inference record checks using actual normalized
hash lookup, wire cursor parser, and original finite EF rule table."""
from pathlib import Path
import sys,gzip
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def parse(raw,w):
    if not w or w[-1]!=1:raise ValueError('marker')
    b=len(w)-1;u=0;fields=0;litfields=0
    def nat():
        nonlocal u,fields
        j=u
        while j<b and w[j]:j+=1
        if j==b:raise ValueError('header')
        k=j-u;p=j+1;r=p+k
        if r>b or k and not w[r-1]:raise ValueError('payload')
        x=sum(w[p+i]<<i for i in range(k))
        u=r;fields+=1;return x
    def lit():
        nonlocal u,litfields
        x=nat()
        if x==0 or u>=b:raise ValueError('lit')
        sign=w[u];u+=1;litfields+=1
        return x,sign
    cap=(len(raw)+len(w)+1)**3
    nodes=[];sz=[0];mv=[0];idx={}
    count=nat()
    if u+count>b:raise ValueError('count')
    for i in range(count):
        op=nat();a=c=0
        if op>=2:a=nat()
        if op>=4:c=nat()
        if op>7:raise ValueError('op')
        if op<2:l=r=v=0
        elif op==2:
            if not a:raise ValueError('var')
            l=r=0;v=a
        elif op==3:
            if a>=i:raise ValueError('child')
            l=a+1;r=v=0
        else:
            if a>=i or c>=i:raise ValueError('child')
            l=a+1;r=c+1;v=0
        key=(op,l,r,v)
        if key in idx:raise ValueError('dup')
        idx[key]=i;nodes.append(key)
        if op<2:size=1;m=0
        elif op==2:size=1+v.bit_length();m=v
        elif op==3:size=1+sz[l];m=mv[l]
        else:size=1+sz[l]+sz[r];m=max(mv[l],mv[r])
        if size>cap:raise ValueError('cap')
        sz.append(size);mv.append(m)
    def node(op,l=0,r=0,v=0):return idx[(op,l,r,v)]
    def vn(n):return node(2,v=n)
    def neg(n):return node(3,l=n+1)
    def bin(op,x,y):return node(op,x+1,y+1)
    def lnode(n,sg):return vn(n) if sg else neg(vn(n))
    def pnode(p,env):
        if isinstance(p,str):return env[p]
        op,*xs=p
        if op<2:return node(op)
        if op==3:return neg(pnode(xs[0],env))
        if op in (4,5,6,7):return bin(op,pnode(xs[0],env),pnode(xs[1],env))
        raise ValueError('pattern')
    cs=E.N.parse_raw(raw)
    n=max((abs(x) for C in cs for x in C),default=0)
    rootid=node(1)
    for C in reversed(cs):
        q=node(0)
        for l in reversed(sorted(C)):q=bin(4,lnode(abs(l),l>0),q)
        rootid=bin(5,q,rootid)
    target=neg(rootid)
    lines=[];total=0;exts=0;lookups=0;records=[]
    N=nat()
    if u+N>b:raise ValueError('line count')
    for i in range(N):
        start=u;out=nat();rule=nat();np=nat()
        if u+np>b:raise ValueError('prem count')
        prem=[nat() for _ in range(np)]
        if out>=count:raise ValueError('out')
        if rule==100:
            if np!=0:raise ValueError('ext prem')
            z=nat();x,sx=lit();y,sy=lit()
            if z!=n+1 or max(x,y)>n:raise ValueError('extension freshness')
            if out!=bin(7,vn(z),bin(5,lnode(x,sx),lnode(y,sy))):raise ValueError('ext binding')
            n=z;exts+=1;lookups+=1
        else:
            if not 0<=rule<len(E.RULES):raise ValueError('rule')
            pats,concl=E.RULES[rule];vs=E.vars_rule(rule)
            if np!=len(pats):raise ValueError('prem arity')
            if u+len(vs)>b:raise ValueError('unpaid env')
            env={v:nat() for v in vs}
            if any(j>=count or mv[j+1]>n for j in env.values()):raise ValueError('env')
            for j,p in zip(prem,pats):
                if j>=i or lines[j]!=pnode(p,env):raise ValueError('prem mismatch')
                lookups+=1
            if out!=pnode(concl,env):raise ValueError('conclusion mismatch')
            lookups+=1
        if mv[out+1]>n:raise ValueError('out maxvar')
        total+=sz[out+1]
        if total>cap:raise ValueError('line cap')
        lines.append(out);records.append((start,u,rule))
    terminal=nat()
    if u!=b or terminal>=len(lines) or lines[terminal]!=target:raise ValueError('terminal')
    return count,N,exts,fields,litfields,lookups,total,records

def test(label,raw,proof):
    result=parse(raw,proof)
    assert E.check_ef(raw,proof)
    count,N,exts,fields,litfields,lookups,total,records=result
    print(label,'arena',count,'lines',N,'extensions',exts,'nat fields',fields,
          'literal fields',litfields,'matched records/premises',lookups,'total expanded size',total)
    return records
tiny=root/'C2561_C2568/R2561'
raw=(tiny/'tiny.raw.bits').read_bytes();proof=(tiny/'tiny.ef.bits').read_bytes()
records=test('tiny',raw,proof)
for name,bad in [('truncate',proof[:-2]+bytes([1])),('trailing-body',proof[:-1]+bytes([0,1])),
  ('bad-first-record',proof[:records[0][0]]+bytes([0])+proof[records[0][0]+1:])]:
    try:parse(raw,bad)
    except (ValueError,KeyError,IndexError):print(name,'rejected')
    else:raise AssertionError(name)
large=root/'C2537_C2544/D2538'
raw=gzip.decompress((large/'m3-full.raw.gz').read_bytes());proof=gzip.decompress((large/'m3-full.ef.gz').read_bytes())
test('stored-affine',raw,proof)
